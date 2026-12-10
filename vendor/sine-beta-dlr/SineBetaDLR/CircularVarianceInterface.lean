module

public import SineBetaDLR.CircularArcVarianceFromCumulative
public import SineBetaDLR.ShortIntervalCountMoment
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

/-- Najnudel–Virág Theorem 1 on the finite circular laws, after the angular
change of scale. A window of length u in a cell of length N corresponds to
angular length 2πu/N. Only the finite-ensemble estimate is needed here. -/
def AngularCircularVarianceBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤
        ENNReal.ofReal (C * Real.log (2 + 2 * Real.pi * u))

/-- The finite centered second moment in the variance input is precisely the
moment of the labelled angular ensemble on its cut interval. -/
theorem periodicGibbs_cumulative_variance_eq_labelledAngular
    (β : ℝ) {N : ℕ} (hN : 0 < N) (u : ℝ) :
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) =
    ∫⁻ θ, ENNReal.ofReal ((((Configuration.ofTuple θ).count
      (Icc (-Real.pi) (-Real.pi + 2 * Real.pi * u / N)) : ℝ) - u) ^ 2) ∂labelledCircularLaw β N := by
  have hm : Measurable (fun γ : Configuration =>
      ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)) :=
    ((((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const u).pow_const 2).ennreal_ofReal
  rw [periodicGibbsConfigurationLaw, periodicCoordinateGibbs_eq_circular_map β N hN,
    Measure.map_map (Configuration.measurable_ofTuple N) (measurable_unfoldCircularTuple N),
    lintegral_map hm ((Configuration.measurable_ofTuple N).comp (measurable_unfoldCircularTuple N))]
  apply lintegral_congr
  intro θ
  have hPos : 0 < (N : ℝ) / (2 * Real.pi) := by positivity
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  let T := Icc (-Real.pi) (-Real.pi + 2 * Real.pi * u / N)
  have hPre : unfoldCircularAngle N ⁻¹' Icc 0 u = T := by
    ext x
    change 0 ≤ unfoldCircularAngle N x ∧ unfoldCircularAngle N x ≤ u ↔
      -Real.pi ≤ x ∧ x ≤ -Real.pi + 2 * Real.pi * u / N
    have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hZero : unfoldCircularAngle N (-Real.pi) = 0 := by
      unfold unfoldCircularAngle
      field_simp
      ring
    have hEnd : unfoldCircularAngle N (-Real.pi + 2 * Real.pi * u / N) = u := by
      unfold unfoldCircularAngle
      field_simp
      ring
    have hStrict : StrictMono (unfoldCircularAngle N) :=
      fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hPos) _
    simpa only [hZero, hEnd] using and_congr
      (hStrict.le_iff_le (a := -Real.pi) (b := x))
      (hStrict.le_iff_le (a := x) (b := -Real.pi + 2 * Real.pi * u / N))
  have hMap : (Configuration.ofTuple (unfoldCircularTuple N θ)).measure =
      (Configuration.ofTuple θ).measure.map (unfoldCircularAngle N) := by
    change (∑ i, Measure.dirac (unfoldCircularAngle N (θ i))) =
      (∑ i, Measure.dirac (θ i)).map (unfoldCircularAngle N)
    rw [Measure.map_finset_sum (measurable_unfoldCircularAngle N).aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_dirac' (measurable_unfoldCircularAngle N)]
  have hc : (Configuration.ofTuple (unfoldCircularTuple N θ)).count (Icc 0 u) =
      (Configuration.ofTuple θ).count T := by
    unfold Configuration.count
    rw [hMap, Measure.map_apply (measurable_unfoldCircularAngle N) measurableSet_Icc, hPre]
  simp only [Function.comp_apply, hc, T]

/-- The mean of the cumulative count under the finite circular law is
exactly the length of the interval in the unit-intensity scaling. -/
theorem periodicGibbs_cumulative_count_mean {β : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) :
    (∫ γ, (γ.count (Icc 0 u) : ℝ) ∂periodicGibbsConfigurationLaw β N) = u := by
  have hM : Measurable (fun γ : Configuration => (γ.count (Icc 0 u) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    hM.aestronglyMeasurable]
  have hEq : (fun γ : Configuration => ENNReal.ofReal (γ.count (Icc 0 u) : ℝ)) =
      fun γ => γ.measure (Icc 0 u) := by
    funext γ
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), ENNReal.ofReal_natCast]
  rw [hEq, periodicGibbsConfigurationLaw_intensity hβ N hN measurableSet_Icc,
    box_of_pos (Nat.cast_pos.mpr hN),
    inter_eq_left.mpr (Icc_subset_Icc le_rfl hu.2), Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hu.1]

/-- The nonnegative moment in the finite angular variance estimate is exactly
the ordinary variance. The finite particle count gives square integrability. -/
theorem periodicGibbs_cumulative_variance_eq_ofReal_variance {β : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) =
    ENNReal.ofReal (ProbabilityTheory.variance (fun γ => (γ.count (Icc 0 u) : ℝ))
      (periodicGibbsConfigurationLaw β N)) := by
  let μ := periodicGibbsConfigurationLaw β N
  let _ : IsProbabilityMeasure μ := periodicGibbsConfigurationLaw_probability hβ N
  let f (γ : Configuration) : ℝ := γ.count (Icc 0 u)
  have hM : Measurable f := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (Configuration.measurable_count measurableSet_Icc)
  have hB : ∀ᵐ γ ∂μ, ‖f γ‖ ≤ (N : ℝ) := by
    filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN] with γ hγ
    have hS : Icc 0 u ⊆ box (N : ℝ) := by
      rw [box_of_pos (Nat.cast_pos.mpr hN)]
      exact Icc_subset_Icc le_rfl hu.2
    have h := (measure_mono (μ := γ.measure) hS).trans_eq hγ.1.2
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h
  have hLp : MemLp f 2 μ := MemLp.of_bound hM.aestronglyMeasurable (N : ℝ) hB
  rw [ProbabilityTheory.ofReal_variance hLp, ProbabilityTheory.evariance_eq_lintegral_ofReal]
  rw [show (∫ γ, f γ ∂μ) = u from periodicGibbs_cumulative_count_mean hβ hN hu]

/-- A complementary interval changes the sign of the centered count.
Endpoint nullity justifies the equality for the closed count convention. -/
theorem periodicGibbs_cumulative_variance_complement
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) =
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 ((N : ℝ) - u)) : ℝ) - ((N : ℝ) - u)) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) := by
  rw [← periodicGibbs_arcCount_secondMoment_eq_cumulative hβ N hN hu.1 hu.2 le_rfl]
  have hNo : ∀ᵐ γ ∂periodicGibbsConfigurationLaw β N, γ.measure {u} = 0 := by
    apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton u))).mp
    rw [periodicGibbsConfigurationLaw_intensity hβ N hN (measurableSet_singleton u)]
    exact measure_mono_null inter_subset_left (measure_singleton u)
  apply lintegral_congr_ae
  filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN, hNo] with γ hγ hγu
  have hd : Disjoint (Ico (0 : ℝ) u) (Icc u (N : ℝ)) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => not_lt_of_ge hy.1 hx.2
  have hUnion : Ico (0 : ℝ) u ∪ Icc u (N : ℝ) = Icc 0 (N : ℝ) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.le.trans hu.2⟩
      · exact ⟨hu.1.trans hx.1, hx.2⟩
    · intro hx
      rcases lt_or_ge x u with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
  have hSplit := measure_union (μ := γ.measure) hd (measurableSet_Icc (a := u) (b := (N : ℝ)))
  have hTotal : γ.measure (Icc 0 (N : ℝ)) = (N : ℝ≥0∞) := by
    simpa only [box_of_pos (Nat.cast_pos.mpr hN)] using hγ.1.2
  rw [hUnion, hTotal, measure_congr (Ico_ae_eq_Icc' hγu), γ.measure_eq_count measurableSet_Icc
    (Metric.isBounded_Icc 0 u), γ.measure_eq_count measurableSet_Icc
    (Metric.isBounded_Icc u (N : ℝ))] at hSplit
  have hNat : N = γ.count (Icc 0 u) + γ.count (Icc u (N : ℝ)) := by exact_mod_cast hSplit
  have hReal : (N : ℝ) = (γ.count (Icc 0 u) : ℝ) + γ.count (Icc u (N : ℝ)) := by
    exact_mod_cast hNat
  congr 1
  rw [show (γ.count (Icc u (N : ℝ)) : ℝ) - ((N : ℝ) - u) =
    -((γ.count (Icc 0 u) : ℝ) - u) by linarith [hReal]]
  ring

private theorem circular_phase_log_le {u : ℝ} (hu : 0 ≤ u) :
    Real.log (2 + 2 * Real.pi * u) ≤
      (1 + Real.log (2 * Real.pi) / Real.log 2) * Real.log (2 + u) := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hπ₀ : 0 < 2 * Real.pi := by positivity
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmul : 2 + 2 * Real.pi * u ≤ (2 * Real.pi) * (2 + u) := by linarith
  have h₁ := Real.log_le_log (by positivity : 0 < 2 + 2 * Real.pi * u) hmul
  rw [Real.log_mul hπ₀.ne' (by positivity : (2 + u) ≠ 0)] at h₁
  have hL : Real.log 2 ≤ Real.log (2 + u) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hC : 0 ≤ Real.log (2 * Real.pi) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hπ) h₂.le
  have hL' := mul_le_mul_of_nonneg_left hL hC
  rw [div_mul_cancel₀ _ h₂.ne'] at hL'
  linarith [show (1 + Real.log (2 * Real.pi) / Real.log 2) * Real.log (2 + u) =
    Real.log (2 + u) + (Real.log (2 * Real.pi) / Real.log 2) * Real.log (2 + u) by ring]

private theorem periodicCircular_unit_count_square_le {β C : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C)
    (hBound : (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 1) : ℝ) - 1) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal C) :
    (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2)
      ∂(periodicCircularProcess β hβ N hN : Measure Configuration)) ≤ ENNReal.ofReal (2*C+2) := by
  let P := periodicCircularProcess β hβ N hN
  let f := fun γ : Configuration => ENNReal.ofReal (((γ.count (Icc 0 1) : ℝ) - 1) ^ 2)
  have hf : Measurable f := by
    have h := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
    exact ((h.sub_const 1).pow_const 2).ennreal_ofReal
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hEq : (∫⁻ γ, f γ ∂(P : Measure Configuration)) =
      ∫⁻ γ, f γ ∂periodicGibbsConfigurationLaw β N := by
    simpa only [f, P, countDiscrepancySecondMoment, sub_zero] using
      (periodicGibbs_arcCount_secondMoment_eq_periodic hβ N hN
        (a := 0) (b := 1) le_rfl zero_le_one hN₁).symm
  calc
    _ ≤ ∫⁻ γ, (2 : ℝ≥0∞) * f γ + 2 ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      have h : (γ.count (Icc 0 1) : ℝ)^2 ≤ 2*((γ.count (Icc 0 1) : ℝ)-1)^2+2 := by
        nlinarith [sq_nonneg ((γ.count (Icc 0 1) : ℝ)-2)]
      apply (ENNReal.ofReal_le_ofReal h).trans
      rw [ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ = 2 * (∫⁻ γ, f γ ∂(P : Measure Configuration)) + 2 := by
      rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul _ hf, lintegral_const,
        measure_univ, mul_one]
    _ ≤ 2 * ENNReal.ofReal C + 2 := by
      rw [hEq]
      gcongr
    _ = ENNReal.ofReal (2*C+2) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- The logarithmic angular estimate alone supplies the entire profile (37).
The complementary interval gives the shorter length. At short lengths,
disjoint interval packing gives a linear bound uniformly in N. -/
theorem AngularCircularVarianceBound.logarithmicCircularCumulativeBound
    {β : ℝ} (hβ : 0 < β) (hRaw : AngularCircularVarianceBound β) :
    LogarithmicCircularCumulativeBound β := by
  obtain ⟨A, hA, hRaw⟩ := hRaw
  let D := A * (1 + Real.log (2 * Real.pi) / Real.log 2)
  have hD : 0 ≤ D := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    exact mul_nonneg hA (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hπ) h₂))
  have hLog (N : ℕ) (hN : 0 < N) (u : ℝ) (hu : u ∈ Icc 0 (N : ℝ)) :
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (D * Real.log (2 + u)) := by
    apply (hRaw N hN u hu).trans
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (circular_phase_log_le hu.1) hA).trans_eq (by simp [D, mul_assoc])
  let B := 2 * D * Real.log 3 + 2
  have hB : 0 ≤ B := by
    exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num)
  let C := 4*B+2+2*D
  have hC : 0 ≤ C := by positivity
  have hShort (N : ℕ) (hN : 0 < N) (u : ℝ)
      (hu : u ∈ Icc 0 (N : ℝ)) (hu₁ : u ≤ 1) :
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*u) := by
    let P := periodicCircularProcess β hβ N hN
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hS := periodicCircularProcess_stationary β hβ N hN
    have hI := periodicCircularProcess_unitIntensity β hβ N hN
    have hMoment := periodicCircular_unit_count_square_le hβ hN
      (mul_nonneg hD (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))
      (by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
        hLog N hN 1 ⟨zero_le_one, hN₁⟩)
    have hFin := hMoment.trans_lt ENNReal.ofReal_lt_top
    have hShort := shortInterval_countDiscrepancySecondMoment_le_explicit hS hI hFin u hu.1 hu₁
    have hB' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMoment
    have hBB : 2 * (D * Real.log 3) + 2 = B := by dsimp [B]; ring
    rw [hBB, ENNReal.toReal_ofReal hB] at hB'
    have hEq := periodicGibbs_arcCount_secondMoment_eq_periodic hβ N hN
      (a := 0) (b := u) le_rfl hu.1 hu.2
    simp only [sub_zero] at hEq
    rw [hEq]
    apply hShort.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hu.1
    dsimp only [C]
    linarith
  refine ⟨C, hC, fun N hN u hu => ?_⟩
  let m := periodicCellMargin (N : ℝ) u
  have hm : m ∈ Icc 0 (N : ℝ) :=
    ⟨periodicCellMargin_nonneg hu, (min_le_left _ _).trans hu.2⟩
  have heq : (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) =
      ∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 m) : ℝ) - m) ^ 2)
        ∂periodicGibbsConfigurationLaw β N := by
    by_cases h : u ≤ (N : ℝ)-u
    · simp [m, periodicCellMargin, min_eq_left h]
    · rw [show m = (N : ℝ)-u from min_eq_right (le_of_not_ge h)]
      exact periodicGibbs_cumulative_variance_complement hβ hN hu
  rw [heq]
  change _ ≤ ENNReal.ofReal (C * periodicVarianceProfile m)
  have hLog₀ : 0 ≤ Real.log (2+m) := Real.log_nonneg (by linarith [hm.1])
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hLogM := (hLog N hN m hm).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDC hLog₀))
  have hLin : (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 m) : ℝ) - m) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*m) :=
    if hm₁ : m ≤ 1 then hShort N hN m hm hm₁ else by
      have hL := Real.log_le_sub_one_of_pos (show 0 < 2+m by linarith [hm.1])
      have hLm : Real.log (2+m) ≤ 2*m := by linarith
      apply (hLog N hN m hm).trans
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ D * (2*m) := mul_le_mul_of_nonneg_left hLm hD
        _ ≤ C*m := by
          rw [← mul_assoc, mul_comm D 2]
          exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm.1
  by_cases hh : m ≤ Real.log (2+m)
  · simpa [periodicVarianceProfile, min_eq_left hh] using hLin
  · simpa [periodicVarianceProfile, min_eq_right (le_of_not_ge hh)] using hLogM

end
end SineBetaDLR
end
