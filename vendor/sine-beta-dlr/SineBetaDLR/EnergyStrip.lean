module

public import SineBetaDLR.TruncatedField
public import SineBetaDLR.EnergyCutoffOrder
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

theorem measurableSet_strip (R : ℝ) : MeasurableSet (strip R) :=
  measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable

theorem strip_mono : Monotone strip := by
  intro R S h X hX
  exact Icc_subset_Icc (neg_le_neg h) h hX

theorem closedBall_subset_strip {r R : ℝ} (hr : r ≤ R) :
    Metric.closedBall (0 : Plane) r ⊆ strip R := by
  intro X hX
  have hx : ‖X‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
  change X 0 ∈ Icc (-R) R
  apply abs_le.mp
  exact (Real.norm_eq_abs (X 0) ▸ PiLp.norm_apply_le X 0).trans (hx.trans hr)

/-- A finite strip limsup gives an eventual linear bound on the unnormalized
squared truncated field. This is the analytic input used in Lemma 9.1. -/
theorem eventually_truncatedField_stripNorm_le {γ : Configuration} {E : Plane → Plane}
    {ε : ℝ} (h : cutoffEnergy γ E ε < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      (∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)) ≤
        ENNReal.ofReal (C * R) := by
  obtain ⟨B, hB, _⟩ := EReal.lt_iff_exists_real_btwn.mp h
  let A := max (B - Real.log ε) 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨4 * Real.pi * A, by positivity, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hB, eventually_gt_atTop (0 : ℝ)] with R hR hr
  let d := (2 * R) * (2 * Real.pi)
  let I := ∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : ENNReal.ofReal d⁻¹ * I ≤ ENNReal.ofReal A := by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    apply (EReal.addLECancellable_coe (Real.log ε)).add_le_add_iff_right.mp
    change stripEnergy γ E ε R < (B : EReal) at hR
    have hN' : stripEnergy γ E ε R =
        ((ENNReal.ofReal d⁻¹ * I : ℝ≥0∞) : EReal) + (Real.log ε : EReal) := by
      unfold stripEnergy
      rw [show d⁻¹ = (2 * R)⁻¹ * (2 * Real.pi)⁻¹ from mul_inv _ _]
    rw [← hN']
    apply hR.le.trans
    rw [EReal.coe_ennreal_ofReal, max_eq_left hA, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [le_max_left (B - Real.log ε) 0]
  have hInv : ENNReal.ofReal d * ENNReal.ofReal d⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one]
  change I ≤ _
  calc
    I = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * I) := by rw [← mul_assoc, hInv, one_mul]
    _ ≤ ENNReal.ofReal d * ENNReal.ofReal A := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hd.le]
      congr 1
      dsimp [d]
      ring

theorem IsFieldEnergy.exists_cutoff_lt_top {γ : Configuration} {E : Plane → Plane} {e : EReal}
    (h : IsFieldEnergy γ E e) (he : e < ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ cutoffEnergy γ E ε < ⊤ := by
  have hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cutoffEnergy γ E ε < ⊤ :=
    (show Tendsto (cutoffEnergy γ E) (𝓝[>] (0 : ℝ)) (𝓝 e) from h)
    (Iio_mem_nhds he)
  have hPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 := self_mem_nhdsWithin
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Iio 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hε₀, hε₁⟩ := (hF.and (hPos.and hSmall)).exists
  exact ⟨ε, hε₀, hε₁, hε⟩

theorem memLp_two_truncatedField_of_cutoff_lt_top {γ : Configuration} {E : Plane → Plane}
    {ε R : ℝ} (hm : AEStronglyMeasurable (truncatedField γ E ε) volume)
    (h : cutoffEnergy γ E ε < ⊤) :
    MemLp (truncatedField γ E ε) 2 (volume.restrict (Metric.closedBall 0 R)) := by
  obtain ⟨C, -, hC⟩ := eventually_truncatedField_stripNorm_le h
  obtain ⟨r, hr, hCr⟩ := ((eventually_ge_atTop R).and hC).exists
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 R)
  have hμ : μ ≤ volume.restrict (strip r) :=
    Measure.restrict_mono (closedBall_subset_strip hr) le_rfl
  have hm' := hm.mono_measure (Measure.restrict_le_self (μ := (volume : Measure Plane))
    (s := Metric.closedBall 0 R))
  apply (memLp_two_iff_integrable_sq_norm hm').mpr
  refine ⟨(continuous_id.pow 2).comp_aestronglyMeasurable hm'.norm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖truncatedField γ E ε _‖))]
  exact ((lintegral_mono' hμ le_rfl).trans hCr).trans_lt ENNReal.ofReal_lt_top

theorem memLp_two_truncatedField_in_strip_of_cutoff_lt_top {γ : Configuration} {E : Plane → Plane}
    {ε R : ℝ} (hm : AEStronglyMeasurable (truncatedField γ E ε) volume)
    (h : cutoffEnergy γ E ε < ⊤) :
    MemLp (truncatedField γ E ε) 2 (volume.restrict (strip R)) := by
  obtain ⟨C, -, hC⟩ := eventually_truncatedField_stripNorm_le h
  obtain ⟨r, hr, hCr⟩ := ((eventually_ge_atTop R).and hC).exists
  let μ := (volume : Measure Plane).restrict (strip R)
  have hμ : μ ≤ volume.restrict (strip r) := Measure.restrict_mono (strip_mono hr) le_rfl
  have hm' := hm.mono_measure (Measure.restrict_le_self (μ := (volume : Measure Plane)) (s := strip R))
  apply (memLp_two_iff_integrable_sq_norm hm').mpr
  refine ⟨(continuous_id.pow 2).comp_aestronglyMeasurable hm'.norm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖truncatedField γ E ε _‖))]
  exact ((lintegral_mono' hμ le_rfl).trans hCr).trans_lt ENNReal.ofReal_lt_top

/-- A witness with a finite cutoff is locally in every admissible exponent.
This uses only the local L² bound after smoothing and the L^p Coulomb singularity. -/
theorem LocallyLq.change_exponent_of_cutoff_lt_top {γ : Configuration} {E : Plane → Plane}
    {ε p q : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hE : LocallyLq q E) (h : cutoffEnergy γ E ε < ⊤) : LocallyLq p E := by
  have hT := hE.truncatedField (zero_lt_one.trans_le hq) hq₂ (γ := γ) (ε := ε)
  have hm := (hT.locallyIntegrable hq).aestronglyMeasurable
  intro R hR
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 R)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hp' : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have h₂ : MemLp (SineBetaDLR.truncatedField γ E ε) 2 μ :=
    memLp_two_truncatedField_of_cutoff_lt_top hm h
  have hSum := (h₂.mono_exponent hp').add (locallyLq_cutoffCorrection γ ε hp hp₂ R hR)
  convert hSum using 1
  funext X
  change E X = (E X - cutoffCorrection γ ε X) + cutoffCorrection γ ε X
  abel

private theorem pointEnergy_lt_transfer {γ : Configuration} {p q a : ℝ}
    (hp : 1 ≤ p) (hp₂ : p < 2) (hq : 1 ≤ q) (hq₂ : q < 2) :
    pointEnergy q γ < (a : EReal) → pointEnergy p γ < (a : EReal) := by
  intro h
  obtain ⟨E, e, hE, hD, hF, he⟩ := (pointEnergy_lt_iff q γ (a : EReal)).mp h
  obtain ⟨ε, -, -, hε⟩ := hF.exists_cutoff_lt_top (he.trans (EReal.coe_lt_top _))
  have hL := hE.change_exponent_of_cutoff_lt_top (zero_lt_one.trans_le hp) hp₂ hq hq₂ hε
  exact (pointEnergy_lt_iff p γ (a : EReal)).mpr ⟨E, e, hL, hD, hF, he⟩

/-- The value of the energy infimum is independent of the local exponent
in the range used in Definition 2.5. -/
theorem pointEnergy_eq_of_exponents {p q : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hq : 1 ≤ q) (hq₂ : q < 2) (γ : Configuration) :
    pointEnergy p γ = pointEnergy q γ := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a, hqA, hAp⟩ := EReal.lt_iff_exists_real_btwn.mp h
    exact (pointEnergy_lt_transfer hp hp₂ hq hq₂ hqA).not_ge hAp.le
  · by_contra! h
    obtain ⟨a, hpA, hAq⟩ := EReal.lt_iff_exists_real_btwn.mp h
    exact (pointEnergy_lt_transfer hq hq₂ hp hp₂ hpA).not_ge hAq.le

theorem processEnergy_eq_of_exponents {p q : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hq : 1 ≤ q) (hq₂ : q < 2) (P : PointProcess) : processEnergy p P = processEnergy q P := by
  unfold processEnergy
  simp_rw [pointEnergy_eq_of_exponents hp hp₂ hq hq₂]

end

end SineBetaDLR

end
