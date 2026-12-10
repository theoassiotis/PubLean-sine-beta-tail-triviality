module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

/-! One-dimensional weighted trace estimates for arXiv:2607.22333v1, Lemma 3.2.

The representative is specified by its fundamental-theorem-of-calculus difference
identity. The passage from a weighted graph completion to such a representative
is a separate obligation.
-/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- The power weight in Lemma 3.2. -/
def traceWeight (β t : ℝ) : ℝ := |t| ^ β

/-- Cauchy--Schwarz, with the square rather than square roots on the right. -/
theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ t, u t * v t ∂μ) ^ 2 ≤
      (∫ t, u t ^ 2 ∂μ) * (∫ t, v t ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
    (by simpa using hu) (by simpa using hv)
  have hn := norm_integral_le_integral_norm (f := fun t => u t * v t) (μ := μ)
  have hbound : |∫ t, u t * v t ∂μ| ≤
      Real.sqrt (∫ t, u t ^ 2 ∂μ) * Real.sqrt (∫ t, v t ^ 2 ∂μ) := by
    calc
      |∫ t, u t * v t ∂μ| ≤ ∫ t, ‖u t‖ * ‖v t‖ ∂μ := by
        simpa only [Real.norm_eq_abs, norm_mul] using hn
      _ ≤ _ := by
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs,
          Real.sqrt_eq_rpow, one_div] using h
  have hu0 : 0 ≤ ∫ t, u t ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hv0 : 0 ≤ ∫ t, v t ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hs := sq_le_sq₀ (abs_nonneg (∫ t, u t * v t ∂μ))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) |>.2 hbound
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0] using hs

/-- The inverse weight has exponent `-β`; its integrability is exactly the
subcritical restriction `β < 1`. -/
theorem trace_inverseWeight_integrable {β R : ℝ} (hβ : β < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-β)) volume 0 R :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- Explicit inverse-weight mass on the positive half interval. -/
theorem trace_inverseWeight_integral {β R : ℝ} (hβ : β < 1) (_hR : 0 ≤ R) :
    (∫ t in (0 : ℝ)..R, t ^ (-β)) = R ^ (1 - β) / (1 - β) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < -β))]
  have hp : 0 < -β + 1 := by linarith
  rw [show -β + 1 = 1 - β by ring]
  simp [Real.zero_rpow (show 1 - β ≠ 0 by linarith)]

/-- Weighted Cauchy--Schwarz also supplies the unweighted `L¹` derivative
needed by the fundamental theorem of calculus. -/
theorem trace_weighted_cauchySchwarz {β a : ℝ} (hβ : β < 1) (ha : 0 ≤ a)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 a)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 a)) :
    IntegrableOn g (Ioc 0 a) ∧
      (∫ t in Ioc 0 a, g t) ^ 2 ≤
        (∫ t in Ioc 0 a, g t ^ 2 * t ^ β) * (a ^ (1 - β) / (1 - β)) := by
  let μ := volume.restrict (Ioc 0 a)
  let u : ℝ → ℝ := fun t => g t * Real.sqrt (t ^ β)
  let v : ℝ → ℝ := fun t => Real.sqrt (t ^ (-β))
  have hu_meas : AEStronglyMeasurable u μ := by
    exact hg.mul (by fun_prop)
  have hv_meas : AEStronglyMeasurable v μ := by fun_prop
  have hu_sq : (fun t => u t ^ 2) =ᵐ[μ] (fun t => g t ^ 2 * t ^ β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [u, mul_pow, Real.sq_sqrt (Real.rpow_nonneg ht.1.le _)]
  have hv_sq : (fun t => v t ^ 2) =ᵐ[μ] (fun t => t ^ (-β)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [v, Real.sq_sqrt (Real.rpow_nonneg ht.1.le _)]
  have hInv : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 a) :=
    by
      simpa only [uIoc_of_le ha] using (trace_inverseWeight_integrable (R := a) hβ).1
  have hu : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq hu_meas).2 (hD.congr hu_sq.symm)
  have hv : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq hv_meas).2 (hInv.congr hv_sq.symm)
  have huv : (fun t => u t * v t) =ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp [u, v]
    rw [mul_assoc, ← Real.sqrt_mul (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, Real.sqrt_one, mul_one]
  refine ⟨(hu.integrable_mul hv).congr huv, ?_⟩
  have hcs := integral_mul_sq_le hu hv
  rw [integral_congr_ae huv, integral_congr_ae hu_sq, integral_congr_ae hv_sq] at hcs
  have hI : (∫ t in Ioc 0 a, t ^ (-β)) = a ^ (1 - β) / (1 - β) := by
    rw [← intervalIntegral.integral_of_le ha]
    exact trace_inverseWeight_integral hβ ha
  dsimp [μ] at hcs
  simpa only [hI] using hcs

/-- The absolutely continuous representative, expressed by its FTC identity. -/
def HasTraceFTC (R : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc 0 R, f a - f 0 = ∫ t in (0 : ℝ)..a, g t

/-- An FTC representative is continuous once its derivative is integrable. -/
theorem HasTraceFTC.continuousOn {R : ℝ} {f g : ℝ → ℝ} (hR : 0 ≤ R)
    (hFTC : HasTraceFTC R f g) (hg : IntegrableOn g (Ioc 0 R)) :
    ContinuousOn f (Icc 0 R) := by
  have hint : IntervalIntegrable g volume 0 R := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hc : ContinuousOn (fun a => f 0 + ∫ t in (0 : ℝ)..a, g t) (Icc 0 R) := by
    have hp : ContinuousOn (fun a => ∫ t in (0 : ℝ)..a, g t) (Icc 0 R) := by
      simpa only [uIcc_of_le hR] using
        (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
    exact hp.const_add (f 0)
  apply hc.congr
  intro a ha
  have := hFTC a ha
  linarith

/-- The FTC specification gives an absolutely continuous representative in
Mathlib's standard sense, not only a continuous trace. -/
theorem HasTraceFTC.absolutelyContinuousOnInterval {R : ℝ} {f g : ℝ → ℝ}
    (hR : 0 ≤ R) (hFTC : HasTraceFTC R f g) (hg : IntegrableOn g (Ioc 0 R)) :
    AbsolutelyContinuousOnInterval f 0 R := by
  have hint : IntervalIntegrable g volume 0 R := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hp := hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 R :=
    (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add hp).congr
  intro a ha
  rw [uIcc_of_le hR] at ha
  simp only [Pi.add_apply]
  have := hFTC a ha
  linarith

/-- Uniform squared oscillation bound from weighted Cauchy--Schwarz and FTC. -/
theorem HasTraceFTC.sq_sub_le {β R : ℝ} (hβ : β < 1) (_hR : 0 ≤ R)
    {f g : ℝ → ℝ} (hFTC : HasTraceFTC R f g)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R))
    {a : ℝ} (ha : a ∈ Icc 0 R) :
    (f a - f 0) ^ 2 ≤
      (∫ t in Ioc 0 R, g t ^ 2 * t ^ β) * (R ^ (1 - β) / (1 - β)) := by
  have hsub : Ioc 0 a ⊆ Ioc 0 R := Ioc_subset_Ioc_right ha.2
  have hga := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hDa := hD.mono_set hsub
  have hc := (trace_weighted_cauchySchwarz hβ ha.1 hga hDa).2
  rw [hFTC a ha, intervalIntegral.integral_of_le ha.1]
  apply hc.trans
  apply mul_le_mul
  · exact setIntegral_mono_set hD
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _))
      (Eventually.of_forall fun t ht => hsub ht)
  · exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow ha.1 ha.2 (by linarith)) (by linarith)
  · exact div_nonneg (Real.rpow_nonneg ha.1 _) (by linarith)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)

/-- The source's choice of a point in `[R/2,R]` from the weighted mass. -/
theorem exists_outer_trace_point {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R)) :
    ∃ a ∈ Icc (R / 2) R,
      f a ^ 2 ≤ (2 / (R * (R / 2) ^ β)) *
        (∫ t in Ioc 0 R, f t ^ 2 * t ^ β) := by
  have hc : ContinuousOn (fun t => f t ^ 2 * t ^ β) (Icc 0 R) :=
    (hf.pow 2).mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hβ))
  have hi : IntegrableOn (fun t => f t ^ 2 * t ^ β) (Icc 0 R) volume :=
    hc.integrableOn_Icc
  have hsub : Icc (R / 2) R ⊆ Ioc 0 R := by
    intro t ht
    exact ⟨lt_of_lt_of_le (by linarith) ht.1, ht.2⟩
  have hisub : IntegrableOn (fun t => f t ^ 2 * t ^ β) (Icc (R / 2) R) :=
    hi.mono_set (hsub.trans Ioc_subset_Icc_self)
  have hlength : 0 < R - R / 2 := by linarith
  obtain ⟨a, ha, hsmall⟩ := exists_le_setAverage
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_zero_iff.2 hlength)
    (by simp [Real.volume_Icc]) hisub
  refine ⟨a, ha, ?_⟩
  have hm : (∫ t in Icc (R / 2) R, f t ^ 2 * t ^ β) ≤
      ∫ t in Ioc 0 R, f t ^ 2 * t ^ β := by
    apply setIntegral_mono_set (hi.mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _))
    exact Eventually.of_forall fun t ht => hsub ht
  rw [setAverage_eq, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal hlength.le, smul_eq_mul] at hsmall
  have hsmall' : f a ^ 2 * a ^ β ≤
      (R - R / 2)⁻¹ * (∫ t in Ioc 0 R, f t ^ 2 * t ^ β) :=
    hsmall.trans (mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hlength.le))
  have hbase : 0 < (R / 2) ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hw : (R / 2) ^ β ≤ a ^ β :=
    Real.rpow_le_rpow (by linarith) ha.1 hβ
  have hsmall'' : f a ^ 2 * (R / 2) ^ β ≤
      (R - R / 2)⁻¹ * (∫ t in Ioc 0 R, f t ^ 2 * t ^ β) :=
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans hsmall'
  apply (le_div_iff₀ hbase).2 at hsmall''
  convert hsmall'' using 1; field_simp; ring

/-- A convenient (nonoptimal) trace constant, depending only on `β` and `R`. -/
def weightedTraceConstant (β R : ℝ) : ℝ :=
  4 / (R * (R / 2) ^ β) + 2 * (R ^ (1 - β) / (1 - β))

theorem weightedTraceConstant_pos {β R : ℝ} (hβ : β < 1) (hR : 0 < R) :
    0 < weightedTraceConstant β R := by
  unfold weightedTraceConstant
  have hw : 0 < (R / 2) ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hpow : 0 < R ^ (1 - β) := Real.rpow_pos_of_pos hR _
  positivity

/-- The FTC representative version of the one-dimensional trace estimate.
This estimate does not use the size of a neighborhood on which `f ≥ 1`. -/
theorem weightedTrace_sq_le {β R : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R)
    {f g : ℝ → ℝ} (hFTC : HasTraceFTC R f g)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R)) :
    f 0 ^ 2 ≤ weightedTraceConstant β R *
      (∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β) := by
  have hL1 := (trace_weighted_cauchySchwarz hβ1 hR.le hg hD).1
  have hf := hFTC.continuousOn hR.le hL1
  have hM : IntegrableOn (fun t => f t ^ 2 * t ^ β) (Ioc 0 R) :=
    ((hf.pow 2).mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hβ0))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  obtain ⟨a, ha, hfa⟩ := exists_outer_trace_point hβ0 hR hf
  have ha' : a ∈ Icc 0 R := ⟨by linarith [ha.1], ha.2⟩
  have hosc := hFTC.sq_sub_le hβ1 hR.le hg hD ha'
  have hM0 : 0 ≤ ∫ t in Ioc 0 R, f t ^ 2 * t ^ β := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)
  have hD0 : 0 ≤ ∫ t in Ioc 0 R, g t ^ 2 * t ^ β := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)
  have hK0 : 0 ≤ 2 / (R * (R / 2) ^ β) := by
    exact div_nonneg (by norm_num) (mul_nonneg hR.le (Real.rpow_nonneg (by linarith) _))
  have hI0 : 0 ≤ R ^ (1 - β) / (1 - β) :=
    div_nonneg (Real.rpow_nonneg hR.le _) (by linarith)
  have hsum : (∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β) =
      (∫ t in Ioc 0 R, f t ^ 2 * t ^ β) + (∫ t in Ioc 0 R, g t ^ 2 * t ^ β) := by
    simp_rw [add_mul]
    exact integral_add hM hD
  rw [hsum]
  unfold weightedTraceConstant
  have hsplit : f 0 ^ 2 ≤ 2 * f a ^ 2 + 2 * (f a - f 0) ^ 2 := by
    nlinarith [sq_nonneg (f a + (f a - f 0))]
  have hfour : 4 / (R * (R / 2) ^ β) = 2 * (2 / (R * (R / 2) ^ β)) := by ring
  rw [hfour]
  nlinarith [mul_nonneg hK0 hD0, mul_nonneg hI0 hM0]

/-- Equation (3.2) for an FTC representative with lower trace at zero. -/
theorem oneDimensional_weightedTraceLowerBound_ac {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R)
    {f g : ℝ → ℝ} (hFTC : HasTraceFTC R f g)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R)) (hf0 : 1 ≤ f 0) :
    1 / weightedTraceConstant β R ≤
      ∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β := by
  apply (div_le_iff₀ (weightedTraceConstant_pos hβ1 hR)).2
  have hs := weightedTrace_sq_le hβ0 hβ1 hR hFTC hg hD
  have hf02 : 1 ≤ f 0 ^ 2 := by nlinarith
  simpa only [mul_comm] using hf02.trans hs

/-- The weighted measure used in the almost-everywhere lower hypothesis. -/
def traceMeasure (β : ℝ) (s : Set ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun t => ENNReal.ofReal (traceWeight β t))

/-- On a positive interval the power weight has the same null sets as
Lebesgue measure, even though it can vanish at zero. -/
theorem traceMeasure_ae_iff {β ε : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂traceMeasure β (Ioc 0 ε), p t) ↔
      ∀ᵐ t ∂(volume.restrict (Ioc 0 ε)), p t := by
  unfold traceMeasure
  have hm : Measurable (fun t => ENNReal.ofReal (traceWeight β t)) := by
    unfold traceWeight
    fun_prop
  rw [ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t ht htmem
    apply ht
    apply ne_of_gt
    apply ENNReal.ofReal_pos.2
    exact Real.rpow_pos_of_pos (abs_pos.2 htmem.1.ne') _
  · intro h
    filter_upwards [h] with t ht
    exact fun _ => ht

/-- A continuous representative with a lower bound almost everywhere in any
right neighborhood of zero has the same lower trace at zero. -/
theorem trace_at_zero_ge_of_ae {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R))
    (hlower : ∀ᵐ t ∂(volume.restrict (Ioc 0 ε)), 1 ≤ f t) : 1 ≤ f 0 := by
  have hfs : ContinuousOn f (Icc 0 ε) :=
    hf.mono (Icc_subset_Icc_right hεR)
  have heq : (fun t => max 1 (f t)) =ᵐ[volume.restrict (Icc 0 ε)] f := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
    filter_upwards [hlower] with t ht
    exact max_eq_right ht
  have hmax : ContinuousOn (fun t => max 1 (f t)) (Icc 0 ε) :=
    continuousOn_const.sup hfs
  have hevery := Measure.eqOn_of_ae_eq heq hmax hfs
    (by rw [interior_Icc, closure_Ioo hε.ne])
  exact max_eq_right_iff.1 (hevery (left_mem_Icc.2 hε.le))

/-- The weighted-a.e. lower hypothesis feeds the trace for an FTC
representative. No neighborhood width enters the constant. -/
theorem oneDimensional_weightedTraceLowerBound_ae {β R ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {f g : ℝ → ℝ} (hFTC : HasTraceFTC R f g)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R))
    (hlower : ∀ᵐ t ∂traceMeasure β (Ioc 0 ε), 1 ≤ f t) :
    1 / weightedTraceConstant β R ≤
      ∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β := by
  have hL1 := (trace_weighted_cauchySchwarz hβ1 hR.le hg hD).1
  have hf := hFTC.continuousOn hR.le hL1
  apply oneDimensional_weightedTraceLowerBound_ac hβ0 hβ1 hR hFTC hg hD
  exact trace_at_zero_ge_of_ae hε hεR hf (traceMeasure_ae_iff.1 hlower)

/-- The one-dimensional lower bound on the paper's symmetric interval, for
an FTC representative. The weighted graph-completion-to-FTC bridge is not
assumed implicitly: it is the explicit `hFTC` hypothesis. -/
theorem oneDimensional_weightedTraceLowerBound {β R ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {f g : ℝ → ℝ} (hFTC : HasTraceFTC R f g)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (-R) R)))
    (hM : IntegrableOn (fun t => f t ^ 2 * traceWeight β t) (Icc (-R) R))
    (hD : IntegrableOn (fun t => g t ^ 2 * traceWeight β t) (Icc (-R) R))
    (hlower : ∀ᵐ t ∂traceMeasure β (Icc (-ε) ε), 1 ≤ f t) :
    1 / weightedTraceConstant β R ≤
      ∫ t in Icc (-R) R, (f t ^ 2 + g t ^ 2) * traceWeight β t := by
  have hsub : Ioc 0 R ⊆ Icc (-R) R := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hgp := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hDp : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R) := by
    apply (hD.mono_set hsub).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [traceWeight, abs_of_pos ht.1]
  have hlowerp : ∀ᵐ t ∂traceMeasure β (Ioc 0 ε), 1 ≤ f t := by
    have hsubε : Ioc 0 ε ⊆ Icc (-ε) ε := by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    unfold traceMeasure at hlower ⊢
    rw [← restrict_withDensity measurableSet_Icc] at hlower
    rw [← restrict_withDensity measurableSet_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset hsubε hlower
  have hp := oneDimensional_weightedTraceLowerBound_ae hβ0 hβ1 hR hε hεR
    hFTC hgp hDp hlowerp
  have heq : (∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β) =
      ∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * traceWeight β t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [traceWeight, abs_of_pos ht.1]
  rw [heq] at hp
  apply hp.trans
  have hE : IntegrableOn (fun t => (f t ^ 2 + g t ^ 2) * traceWeight β t)
      (Icc (-R) R) := by
    simpa only [Pi.add_def, add_mul] using hM.add hD
  apply setIntegral_mono_set hE
  · exact Eventually.of_forall fun t =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)
  · exact Eventually.of_forall fun t ht => hsub ht

/-- The quantitative `L²(w) → L¹` bridge used for weighted graph limits. -/
theorem trace_weighted_L2_tendsto_L1 {β R : ℝ} (hβ : β < 1) (hR : 0 ≤ R)
    {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc 0 R)))
    (hi : ∀ n, IntegrableOn (fun t => v n t ^ 2 * t ^ β) (Ioc 0 R))
    (hlim : Tendsto (fun n => ∫ t in Ioc 0 R, v n t ^ 2 * t ^ β) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (v n) (Ioc 0 R)) ∧
      Tendsto (fun n => ∫ t in Ioc 0 R, |v n t|) atTop (𝓝 0) := by
  have hL1 : ∀ n, IntegrableOn (v n) (Ioc 0 R) :=
    fun n => (trace_weighted_cauchySchwarz hβ hR (hv n) (hi n)).1
  refine ⟨hL1, ?_⟩
  have hbound (n : ℕ) : (∫ t in Ioc 0 R, |v n t|) ^ 2 ≤
      (∫ t in Ioc 0 R, v n t ^ 2 * t ^ β) * (R ^ (1 - β) / (1 - β)) := by
    have hm : AEStronglyMeasurable (fun t => |v n t|) (volume.restrict (Ioc 0 R)) :=
      (hv n).norm
    have hn : IntegrableOn (fun t => |v n t| ^ 2 * t ^ β) (Ioc 0 R) := by
      simpa only [sq_abs] using hi n
    simpa only [sq_abs] using (trace_weighted_cauchySchwarz hβ hR hm hn).2
  have hs : Tendsto (fun n => (∫ t in Ioc 0 R, |v n t|) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound (by simpa using (hlim.mul_const
      (R ^ (1 - β) / (1 - β))))
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _)),
    Real.sqrt_zero] using hsqrt

/-- `L¹` convergence of derivatives passes to each FTC difference integral. -/
theorem trace_primitive_tendsto {R : ℝ} {v : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hv : ∀ n, IntegrableOn (v n) (Ioc 0 R)) (hg : IntegrableOn g (Ioc 0 R))
    (hlim : Tendsto (fun n => ∫ t in Ioc 0 R, |v n t - g t|) atTop (𝓝 0))
    {a : ℝ} (ha : a ∈ Icc 0 R) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..a, v n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hlim
  intro n
  rw [Real.dist_eq, intervalIntegral.integral_of_le ha.1,
      intervalIntegral.integral_of_le ha.1,
    ← integral_sub ((hv n).mono_set (Ioc_subset_Ioc_right ha.2))
        (hg.mono_set (Ioc_subset_Ioc_right ha.2))]
  simp only [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_set ((hv n).sub hg).norm
      (Eventually.of_forall fun _ => norm_nonneg _)
  exact Eventually.of_forall fun t ht => Ioc_subset_Ioc_right ha.2 ht

/-- A weighted graph-limit adapter. The function components converge in
`L²(w)`, the derivative components converge in weighted squared integral,
and the approximants satisfy FTC. The resulting representative agrees with
the original function weighted-a.e. on the positive half interval.

This discharges the one-dimensional representative construction once a
weighted graph completion has been realized by such a pair of limits. It
does not assert the separate two-dimensional slicing/domain bridge. -/
theorem exists_traceFTCRepresentative_of_weightedGraphLimit {β R : ℝ}
    (hβ : β < 1) (hR : 0 < R) {f g : ℝ → ℝ} {u v : ℕ → ℝ → ℝ}
    (hFTC : ∀ n, HasTraceFTC R (u n) (v n))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R))
    (hv : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc 0 R)))
    (hDiff : ∀ n, IntegrableOn (fun t => (v n t - g t) ^ 2 * t ^ β) (Ioc 0 R))
    (hflim : Tendsto (fun n => eLpNorm (u n - f) 2 (traceMeasure β (Ioc 0 R)))
      atTop (𝓝 0))
    (hglim : Tendsto (fun n => ∫ t in Ioc 0 R, (v n t - g t) ^ 2 * t ^ β)
      atTop (𝓝 0)) :
    ∃ F : ℝ → ℝ, HasTraceFTC R F g ∧ F =ᵐ[traceMeasure β (Ioc 0 R)] f := by
  have hgL1 := (trace_weighted_cauchySchwarz hβ hR.le hg hD).1
  have hbridge := trace_weighted_L2_tendsto_L1 hβ hR.le
    (fun n => (hv n).sub hg) hDiff hglim
  have hvL1 (n : ℕ) : IntegrableOn (v n) (Ioc 0 R) := by
    have hi := (hbridge.1 n).add hgL1
    simpa only [sub_add_cancel] using hi
  have hprim (a : ℝ) (ha : a ∈ Icc 0 R) :=
    trace_primitive_tendsto hvL1 hgL1 hbridge.2 ha
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hflim).exists_seq_tendsto_ae
  have hae' := traceMeasure_ae_iff.1 hae
  obtain ⟨a, ha, hpointa⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simpa [Real.volume_Ioc] using (ENNReal.ofReal_ne_zero_iff.2 hR)) hae'
  have ha' : a ∈ Icc 0 R := ⟨ha.1.le, ha.2⟩
  let c : ℝ := f a - ∫ t in (0 : ℝ)..a, g t
  let F : ℝ → ℝ := fun b => c + ∫ t in (0 : ℝ)..b, g t
  have hbase : Tendsto (fun n => u (ns n) 0) atTop (𝓝 c) := by
    have hh := hpointa.sub ((hprim a ha').comp hns.tendsto_atTop)
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      have := hFTC (ns n) a ha'
      dsimp only [Function.comp_apply]
      linarith
  have hpoint (b : ℝ) (hb : b ∈ Icc 0 R) :
      Tendsto (fun n => u (ns n) b) atTop (𝓝 (F b)) := by
    have hh := hbase.add ((hprim b hb).comp hns.tendsto_atTop)
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      have := hFTC (ns n) b hb
      dsimp only [Function.comp_apply]
      linarith
  refine ⟨F, ?_, ?_⟩
  · intro b hb
    dsimp [F]
    simp only [intervalIntegral.integral_same, add_zero, add_sub_cancel_left]
  · apply traceMeasure_ae_iff.2
    filter_upwards [hae', ae_restrict_mem measurableSet_Ioc] with b hb hbmem
    exact tendsto_nhds_unique (hpoint b ⟨hbmem.1.le, hbmem.2⟩) hb

/-- Equation (3.2) for explicit weighted graph limits. In particular the
lower hypothesis is imposed on the original weighted-a.e. function, not
on a preselected continuous version. The constant is independent of `ε`. -/
theorem oneDimensional_weightedTraceLowerBound_graphLimit {β R ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {f g : ℝ → ℝ} {u v : ℕ → ℝ → ℝ}
    (hFTC : ∀ n, HasTraceFTC R (u n) (v n))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (hD : IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R))
    (hv : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc 0 R)))
    (hDiff : ∀ n, IntegrableOn (fun t => (v n t - g t) ^ 2 * t ^ β) (Ioc 0 R))
    (hflim : Tendsto (fun n => eLpNorm (u n - f) 2 (traceMeasure β (Ioc 0 R)))
      atTop (𝓝 0))
    (hglim : Tendsto (fun n => ∫ t in Ioc 0 R, (v n t - g t) ^ 2 * t ^ β)
      atTop (𝓝 0))
    (hlower : ∀ᵐ t ∂traceMeasure β (Ioc 0 ε), 1 ≤ f t) :
    1 / weightedTraceConstant β R ≤
      ∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β := by
  obtain ⟨F, hF, hFf⟩ := exists_traceFTCRepresentative_of_weightedGraphLimit
    hβ1 hR hFTC hg hD hv hDiff hflim hglim
  have heq : F =ᵐ[volume.restrict (Ioc 0 R)] f := traceMeasure_ae_iff.1 hFf
  have heqε := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hεR) heq
  have hFlow : ∀ᵐ t ∂traceMeasure β (Ioc 0 ε), 1 ≤ F t := by
    apply traceMeasure_ae_iff.2
    filter_upwards [traceMeasure_ae_iff.1 hlower, heqε] with t ht heqt
    simpa only [heqt] using ht
  have hbound := oneDimensional_weightedTraceLowerBound_ae hβ0 hβ1 hR hε hεR hF hg hD hFlow
  have henergy : (∫ t in Ioc 0 R, (F t ^ 2 + g t ^ 2) * t ^ β) =
      ∫ t in Ioc 0 R, (f t ^ 2 + g t ^ 2) * t ^ β := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  rwa [henergy] at hbound

end
end CollisionNoncollision
