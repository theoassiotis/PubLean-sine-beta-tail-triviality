module

public import SineBetaDLR.DLRCoupledKernelLimit
public import SineBetaDLR.CountingIntegrals

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SineBetaDLR

noncomputable section

theorem measurable_dlrAnchoredCutoffRow (Λ : Window) (p : ℕ) (x : ℝ) :
    Measurable (fun γ => dlrAnchoredCutoffRow Λ γ p x) := by
  have hK : Measurable (dlrAnchoredExteriorRow x) := by
    unfold dlrAnchoredExteriorRow logKernel
    fun_prop
  exact (measurable_counting_integral hK).comp
    (Configuration.measurable_restrict (measurableSet_Icc.diff Λ.measurable))

theorem measurable_finiteCircularAnchoredRow (N : ℕ) (Λ : Window) (x : ℝ) :
    Measurable (fun γ => finiteCircularAnchoredRow N Λ γ x) := by
  have hRow (t : ℝ) : Measurable (fun γ =>
      finiteCircularExteriorRow N Λ (exteriorCountDatum Λ γ).1 t) := by
    have hP : Measurable (fun y => periodicLogSineKernel (N : ℝ) (t-y)) := by
      unfold periodicLogSineKernel
      fun_prop
    exact ((measurable_counting_integral hP).comp
      (Configuration.measurable_restrict (measurableSet_Ico.diff Λ.measurable))).comp
        (measurable_exteriorCountDatum Λ).fst
  exact (hRow x).sub (hRow 0)

/-- Borel version of the limiting single-particle anchored row. -/
def borelDLRExteriorRow (Λ : Window) (γ : Configuration) (x : ℝ) : ℝ :=
  (limsup (fun p : ℕ => (dlrAnchoredCutoffRow Λ γ p x : EReal)) atTop).toReal

theorem measurable_borelDLRExteriorRow (Λ : Window) (x : ℝ) :
    Measurable (fun γ => borelDLRExteriorRow Λ γ x) :=
  (Measurable.limsup (fun p => (measurable_dlrAnchoredCutoffRow Λ p x).coe_real_ereal)).ereal_toReal

/-- The same Borel row realizes the uniform limit for almost every
configuration, with the symmetric cutoff built into its definition. -/
theorem LinearCountDiscrepancy.ae_tendstoUniformlyOn_borelDLRExteriorRow
    {P : PointProcess} (hP : LinearCountDiscrepancy P) (hI : UnitIntensity P)
    (Λ : Window) {B : ℝ} (hB : 0 < B) (hΛ : Λ.carrier ⊆ Icc (-B) B) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      TendstoUniformlyOn (dlrAnchoredCutoffRow Λ γ) (borelDLRExteriorRow Λ γ) atTop Λ.carrier := by
  let A := B+1
  filter_upwards [hP.ae_integrable_dlrFarSideDiscrepancy .left A,
    hP.ae_integrable_dlrFarSideDiscrepancy .right A,
    ae_measure_singleton_eq_zero hI (-A), ae_measure_singleton_eq_zero hI A]
    with γ hL hR hNeg hPos
  have hS (side : BoundarySide) :
      IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2) (Ioi 0) := by
    cases side
    · exact hL
    · exact hR
  have h := tendstoUniformlyOn_dlrAnchoredCutoffRow Λ γ hB le_rfl hΛ hNeg hPos hS
  have he (x : ℝ) (hx : x ∈ Λ.carrier) :
      borelDLRExteriorRow Λ γ x = dlrAnchoredCutoffRowLimit Λ A γ x := by
    have hh := (continuous_coe_real_ereal.continuousAt.tendsto.comp (h.tendsto_at hx)).limsup_eq
    rw [borelDLRExteriorRow, (show limsup (fun p : ℕ =>
      (dlrAnchoredCutoffRow Λ γ p x : EReal)) atTop =
        (dlrAnchoredCutoffRowLimit Λ A γ x : EReal) by exact hh), EReal.toReal_coe]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x hx
  rw [he x hx]
  exact hn x hx

theorem continuousOn_dlrAnchoredCutoffRow (Λ : Window) (γ : Configuration) (p : ℕ) :
    ContinuousOn (dlrAnchoredCutoffRow Λ γ p) Λ.carrier := by
  have h (x : ℝ) :
      dlrAnchoredCutoffRow Λ γ p x =
        (∫ y in cutoff p \ Λ.carrier, logKernel (x-y) ∂γ.measure) -
        ∫ y in cutoff p \ Λ.carrier, logKernel (-y) ∂γ.measure := by
    unfold dlrAnchoredCutoffRow dlrAnchoredExteriorRow
    rw [integral_sub]
    · apply γ.integrable_restrict_bounded
      · exact measurableSet_Icc.diff Λ.measurable
      · exact (Metric.isBounded_Icc _ _).subset sdiff_subset
    · apply γ.integrable_restrict_bounded
      · exact measurableSet_Icc.diff Λ.measurable
      · exact (Metric.isBounded_Icc _ _).subset sdiff_subset
  rw [funext h]
  exact (continuousOn_finiteExteriorPotential Λ p γ).sub continuousOn_const

theorem continuousOn_finiteCircularAnchoredRow {N : ℕ} (hN : 0 < N)
    (Λ : Window) (hΛ : Λ.carrier ⊆ circularCell N) (γ : Configuration) :
    ContinuousOn (finiteCircularAnchoredRow N Λ γ) Λ.carrier := by
  let ξ := (exteriorCountDatum Λ γ).1
  let T := circularCell N \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Ico.diff Λ.measurable
  have hTb : Bornology.IsBounded T := (Metric.isBounded_Ico _ _).subset sdiff_subset
  let ζ := ξ.restrict T hT
  obtain ⟨X, hXT, hNat, hX⟩ := ζ.exists_finset_sum_smul_dirac_of_inside hT
    (ξ.restrict_inside hT) (ξ.restrict_fibre hT hTb).2
  have hRep (x : ℝ) : finiteCircularExteriorRow N Λ ξ x =
      ∑ y ∈ X, (ζ.measure {y}).toReal * periodicLogSineKernel (N : ℝ) (x-y) := by
    change (∫ y, periodicLogSineKernel (N : ℝ) (x-y) ∂ζ.measure) = _
    conv_lhs => rw [hX]
    rw [integral_finsetSum_measure]
    · simp [smul_eq_mul]
    · intro y hy
      obtain ⟨k, _, hk⟩ := hNat y hy
      rw [hk]
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  change ContinuousOn
    (fun x => finiteCircularExteriorRow N Λ ξ x - finiteCircularExteriorRow N Λ ξ 0) Λ.carrier
  apply ContinuousOn.sub _ continuousOn_const
  rw [funext hRep]
  apply continuousOn_finsetSum
  intro y hy
  have hyC : y ∈ circularCell N := (hXT hy).1
  have hOut : y ∉ Λ.carrier := (hXT hy).2
  apply ContinuousOn.const_mul
  unfold periodicLogSineKernel
  apply ContinuousOn.neg
  apply Real.continuousOn_log.comp (s := Λ.carrier) (t := ({0}ᶜ : Set ℝ)) (by fun_prop)
  intro x hx
  have hxC := hΛ hx
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : -(N : ℝ)/2 ≤ x ∧ x < (N : ℝ)/2 := hxC
  have hh' : -(N : ℝ)/2 ≤ y ∧ y < (N : ℝ)/2 := hyC
  have hlow : -Real.pi < Real.pi * (x-y) / (N : ℝ) := by
    apply (lt_div_iff₀ hn).mpr
    nlinarith [Real.pi_pos, hh.1, hh'.2]
  have hhigh : Real.pi * (x-y) / (N : ℝ) < Real.pi := by
    apply (div_lt_iff₀ hn).mpr
    nlinarith [Real.pi_pos, hh.2, hh'.1]
  change |2 * Real.sin (Real.pi * (x-y)/(N : ℝ))| ≠ 0
  apply abs_ne_zero.mpr
  apply mul_ne_zero (by norm_num)
  rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt hlow hhigh]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero
    (sub_ne_zero.mpr fun he => hOut (he ▸ hx))) hn.ne'

end

end SineBetaDLR

end
