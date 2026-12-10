module

public import SineBetaDLR.CoulombTruncation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace SineBetaDLR
noncomputable section

/-- The continuous representative of the difference of two Coulomb truncations. -/
def annularTest (α η : ℝ) (X : Plane) : ℝ :=
  if ‖X‖ ≤ α then -Real.log (η / α)
  else if ‖X‖ < η then -Real.log (η / ‖X‖)
  else 0

theorem annularTest_eq_truncationPotential_sub {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {X : Plane} (hX : X ≠ 0) :
    annularTest α η X = truncationPotential α X - truncationPotential η X := by
  have hη : 0 < η := hα.trans hαη
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX
  by_cases hna : ‖X‖ ≤ α
  · rw [annularTest, ite_eq_left hna, truncationPotential, ite_eq_right hX,
      truncationPotential, ite_eq_right hX,
      max_eq_left (Real.log_nonneg ((one_le_div hn).mpr hna)),
      max_eq_left (Real.log_nonneg ((one_le_div hn).mpr (hna.trans hαη.le))),
      Real.log_div hη.ne' hα.ne', Real.log_div hα.ne' hn.ne', Real.log_div hη.ne' hn.ne']
    ring
  · rw [annularTest, ite_eq_right hna, truncationPotential_eq_zero_of_le hα (not_le.mp hna).le]
    by_cases hnη : ‖X‖ < η
    · rw [ite_eq_left hnη, truncationPotential, ite_eq_right hX,
        max_eq_left (Real.log_nonneg ((one_le_div hn).mpr hnη.le))]
      ring
    · rw [ite_eq_right hnη, truncationPotential_eq_zero_of_le hη (not_lt.mp hnη)]
      ring

                                                                             
                                                                     
theorem ae_hasFDerivAt_annularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    ∀ᵐ X : Plane ∂volume, HasFDerivAt (annularTest α η)
      (innerSL ℝ (truncationGradient α X - truncationGradient η X)) X := by
  have hzero : ∀ᵐ X : Plane ∂volume, X ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_hasFDerivAt_truncationPotential hα,
    ae_hasFDerivAt_truncationPotential (hα.trans hαη), hzero] with X hXa hXη hX
  have hderiv := hXa.sub hXη
  rw [← map_sub] at hderiv
  apply hderiv.congr_of_eventuallyEq
  have hlocal : ∀ᶠ Y : Plane in 𝓝 X, Y ≠ 0 := isOpen_ne.mem_nhds hX
  filter_upwards [hlocal] with Y hY
  exact annularTest_eq_truncationPotential_sub hα hαη hY

/-- Smooth cutoff of the reciprocal radial derivative, in squared radius. -/
def annularSlope (α η : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((k : ℝ) * (t - α ^ 2)) *
    Real.smoothTransition ((k : ℝ) * (η ^ 2 - t)) / (2 * t)

/-- The smoothed radial primitive, written in squared radius to be smooth at zero. -/
def annularProfile (α η : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  ∫ t in η ^ 2..r, annularSlope α η k t

def smoothAnnularTest (α η : ℝ) (k : ℕ) (X : Plane) : ℝ :=
  annularProfile α η k (‖X‖ ^ 2)

theorem annularSlope_eq_zero_of_le {α η t : ℝ} (k : ℕ) (ht : t ≤ α ^ 2) :
    annularSlope α η k t = 0 := by
  rw [annularSlope, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg k) (sub_nonpos.mpr ht)), zero_mul, zero_div]

theorem annularSlope_eq_zero_of_ge {α η t : ℝ} (k : ℕ) (ht : η ^ 2 ≤ t) :
    annularSlope α η k t = 0 := by
  rw [annularSlope, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg k) (sub_nonpos.mpr ht)), mul_zero, zero_div]

theorem contDiff_annularSlope {α η : ℝ} (hα : 0 < α) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (annularSlope α η k) := by
  have hleft : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      Real.smoothTransition ((k : ℝ) * (t - α ^ 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hright : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      Real.smoothTransition ((k : ℝ) * (η ^ 2 - t))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hlocal : ∀ᶠ s : ℝ in 𝓝 0, s < α ^ 2 := isOpen_Iio.mem_nhds (sq_pos_of_pos hα)
    filter_upwards [hlocal] with s hs
    exact annularSlope_eq_zero_of_le k hs.le
  · exact (hleft.mul hright).contDiffAt.div
      (contDiff_const.mul contDiff_id).contDiffAt (mul_ne_zero (by norm_num) ht)

theorem annularSlope_nonneg {α η : ℝ} (hα : 0 < α) (k : ℕ) (t : ℝ) :
    0 ≤ annularSlope α η k t := by
  by_cases ht : t ≤ α ^ 2
  · rw [annularSlope_eq_zero_of_le k ht]
  · have htpos : 0 < t := lt_trans (sq_pos_of_pos hα) (not_le.mp ht)
    exact div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)) (by positivity)

theorem annularSlope_le {α η : ℝ} (hα : 0 < α) (k : ℕ) (t : ℝ) :
    annularSlope α η k t ≤ 1 / (2 * α ^ 2) := by
  by_cases ht : t ≤ α ^ 2
  · rw [annularSlope_eq_zero_of_le k ht]
    positivity
  · have htpos : 0 < t := lt_trans (sq_pos_of_pos hα) (not_le.mp ht)
    have hprod : Real.smoothTransition ((k : ℝ) * (t - α ^ 2)) *
        Real.smoothTransition ((k : ℝ) * (η ^ 2 - t)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one _)
    calc
      _ ≤ 1 / (2 * t) := div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith [not_le.mp ht])

theorem hasDerivAt_annularProfile {α η : ℝ} (hα : 0 < α) (k : ℕ) (r : ℝ) :
    HasDerivAt (annularProfile α η k) (annularSlope α η k r) r := by
  have hc := (contDiff_annularSlope (η := η) hα k).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem contDiff_annularProfile {α η : ℝ} (hα : 0 < α) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (annularProfile α η k) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_annularProfile hα k r).differentiableAt, ?_⟩
  convert contDiff_annularSlope (η := η) hα k using 1
  ext r
  exact (hasDerivAt_annularProfile hα k r).deriv

theorem contDiff_smoothAnnularTest {α η : ℝ} (hα : 0 < α) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothAnnularTest α η k) :=
  (contDiff_annularProfile (η := η) hα k).comp (contDiff_norm_sq ℝ)

theorem hasFDerivAt_smoothAnnularTest {α η : ℝ} (hα : 0 < α) (k : ℕ) (X : Plane) :
    HasFDerivAt (smoothAnnularTest α η k)
      ((annularSlope α η k (‖X‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ X)) X := by
  have hn : HasFDerivAt (fun Y : Plane => ‖Y‖ ^ 2) ((2 : ℝ) • innerSL ℝ X) X := by
    simpa only [two_smul, two_nsmul] using (hasStrictFDerivAt_norm_sq X).hasFDerivAt
  exact (hasDerivAt_annularProfile hα k (‖X‖ ^ 2)).comp_hasFDerivAt X hn

private theorem eventually_smoothTransition_mul_eq_one {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, Real.smoothTransition ((k : ℝ) * c) = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  filter_upwards [eventually_ge_atTop N] with k hk
  apply Real.smoothTransition.one_of_one_le
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have := (div_lt_iff₀ hc).mp (hN.trans_le hk')
  nlinarith

/-- At every scalar radius the cutoff slopes converge, including the endpoints. -/
theorem tendsto_annularSlope (α η t : ℝ) :
    Tendsto (fun k : ℕ => annularSlope α η k t) atTop
      (𝓝 (if α ^ 2 < t ∧ t < η ^ 2 then 1 / (2 * t) else 0)) := by
  by_cases ht : α ^ 2 < t ∧ t < η ^ 2
  · rw [ite_eq_left ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothTransition_mul_eq_one (sub_pos.mpr ht.1),
      eventually_smoothTransition_mul_eq_one (sub_pos.mpr ht.2)] with k hk1 hk2
    simp [annularSlope, hk1, hk2]
  · rw [ite_eq_right ht]
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro k
    rcases not_and_or.mp ht with h | h
    · exact (annularSlope_eq_zero_of_le k (not_lt.mp h)).symm
    · exact (annularSlope_eq_zero_of_ge k (not_lt.mp h)).symm

theorem annularProfile_eq_zero_of_ge {α η r : ℝ} (k : ℕ) (hr : η ^ 2 ≤ r) :
    annularProfile α η k r = 0 := by
  apply intervalIntegral.integral_zero_ae
  apply ae_of_all
  intro t ht
  rw [uIoc_of_le hr] at ht
  exact annularSlope_eq_zero_of_ge k ht.1.le

theorem smoothAnnularTest_eq_zero_of_le {α η : ℝ} (hη : 0 ≤ η) (k : ℕ) {X : Plane}
    (hX : η ≤ ‖X‖) : smoothAnnularTest α η k X = 0 := by
  apply annularProfile_eq_zero_of_ge
  nlinarith [norm_nonneg X]

theorem hasCompactSupport_smoothAnnularTest {α η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    HasCompactSupport (smoothAnnularTest α η k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) η)
  intro X hX
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hx
  exact hX (smoothAnnularTest_eq_zero_of_le hη k (not_le.mp hx).le)

theorem annularProfile_eq_neg_integral_max {α η r : ℝ} (hα : 0 < α) (_hαη : α ≤ η)
    (k : ℕ) (_hr : r ≤ η ^ 2) :
    annularProfile α η k r = -(∫ t in max r (α ^ 2)..η ^ 2, annularSlope α η k t) := by
  have hc := (contDiff_annularSlope (η := η) hα k).continuous
  rw [annularProfile, intervalIntegral.integral_symm]
  by_cases hra : r ≤ α ^ 2
  · rw [max_eq_right hra]
    have hz : (∫ t in r..α ^ 2, annularSlope α η k t) = 0 := by
      apply intervalIntegral.integral_zero_ae
      apply ae_of_all
      intro t ht
      rw [uIoc_of_le hra] at ht
      exact annularSlope_eq_zero_of_le k ht.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) r (α ^ 2)) (hc.intervalIntegrable (μ := volume) (α ^ 2) (η ^ 2))
    rw [hz, zero_add] at hadd
    rw [hadd]
  · rw [max_eq_left (not_le.mp hra).le]

/-- A common bound on all scalar approximants, independent of the smoothing index. -/
theorem norm_smoothAnnularTest_le {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (k : ℕ) (X : Plane) :
    ‖smoothAnnularTest α η k X‖ ≤ (η ^ 2 - α ^ 2) / (2 * α ^ 2) := by
  have hη : 0 < η := hα.trans hαη
  have hab : α ^ 2 ≤ η ^ 2 := by nlinarith
  have hK : 0 ≤ 1 / (2 * α ^ 2) := by positivity
  by_cases hx : η ≤ ‖X‖
  · rw [smoothAnnularTest_eq_zero_of_le hη.le k hx, norm_zero]
    exact div_nonneg (sub_nonneg.mpr hab) (by positivity)
  · have hnorm : ‖X‖ ^ 2 ≤ η ^ 2 := by nlinarith [norm_nonneg X, not_le.mp hx]
    rw [smoothAnnularTest, annularProfile_eq_neg_integral_max hα hαη.le k hnorm, norm_neg]
    have hb : max (‖X‖ ^ 2) (α ^ 2) ≤ η ^ 2 := max_le hnorm hab
    have ha : α ^ 2 ≤ max (‖X‖ ^ 2) (α ^ 2) := le_max_right _ _
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := max (‖X‖ ^ 2) (α ^ 2)) (b := η ^ 2)
      (fun t _ => show ‖annularSlope α η k t‖ ≤ 1 / (2 * α ^ 2) by
        rw [Real.norm_eq_abs, abs_of_nonneg (annularSlope_nonneg hα k t)]
        exact annularSlope_le hα k t)
    apply hbound.trans
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    calc
      _ ≤ (1 / (2 * α ^ 2)) * (η ^ 2 - α ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring

/-- A common bound on the derivatives; every derivative is supported in the fixed ball. -/
theorem norm_fderiv_smoothAnnularTest_le {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (k : ℕ) (X : Plane) :
    ‖fderiv ℝ (smoothAnnularTest α η k) X‖ ≤ η / α ^ 2 := by
  rw [(hasFDerivAt_smoothAnnularTest hα k X).fderiv]
  by_cases hx : η ≤ ‖X‖
  · have hsq : η ^ 2 ≤ ‖X‖ ^ 2 := by nlinarith [norm_nonneg X, hα.trans hαη]
    rw [annularSlope_eq_zero_of_ge k hsq, zero_smul, norm_zero]
    exact div_nonneg (hα.trans hαη).le (sq_nonneg α)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (annularSlope_nonneg hα k _),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), innerSL_apply_norm]
    have h1 := mul_le_mul_of_nonneg_right (annularSlope_le (η := η) hα k (‖X‖ ^ 2))
      (show 0 ≤ 2 * ‖X‖ by positivity)
    apply h1.trans
    have h2 := mul_le_mul_of_nonneg_left (not_le.mp hx).le
      (show 0 ≤ 1 / α ^ 2 by positivity)
    convert h2 using 1 <;> field_simp

theorem fderiv_smoothAnnularTest_eq_zero_of_le {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    (k : ℕ) {X : Plane} (hX : η ≤ ‖X‖) :
    fderiv ℝ (smoothAnnularTest α η k) X = 0 := by
  have hsq : η ^ 2 ≤ ‖X‖ ^ 2 := by nlinarith [norm_nonneg X]
  rw [(hasFDerivAt_smoothAnnularTest hα k X).fderiv,
    annularSlope_eq_zero_of_ge k hsq, zero_smul]

private theorem annularSlope_limit_clm {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (X : Plane) (hXa : ‖X‖ ≠ α) (hXη : ‖X‖ ≠ η) :
    (if α ^ 2 < ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 < η ^ 2 then 1 / (2 * ‖X‖ ^ 2) else 0) •
      ((2 : ℝ) • innerSL ℝ X) = innerSL ℝ (truncationGradient α X - truncationGradient η X) := by
  have hn := norm_nonneg X
  rcases lt_or_gt_of_ne hXa with hxa | hax
  · have hxη : ‖X‖ < η := hxa.trans hαη
    have hs : ¬(α ^ 2 < ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 < η ^ 2) := by
      intro h
      nlinarith
    simp [hs, truncationGradient, hxa, hxη]
  · rcases lt_or_gt_of_ne hXη with hxη | hηx
    · have hs : α ^ 2 < ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 < η ^ 2 := by constructor <;> nlinarith
      ext V
      simp only [ite_eq_left hs, smul_apply, innerSL_apply_apply, real_inner_smul_left,
        truncationGradient, ite_eq_right (not_lt.mpr hax.le), ite_eq_left hxη,
        zero_sub, neg_smul, neg_neg, smul_eq_mul]
      ring
    · have hs : ¬(α ^ 2 < ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 < η ^ 2) := by
        intro h
        nlinarith [hα.trans hαη]
      simp [hs, truncationGradient, not_lt.mpr hax.le, not_lt.mpr hηx.le]

theorem tendsto_fderiv_smoothAnnularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (X : Plane) (hXa : ‖X‖ ≠ α) (hXη : ‖X‖ ≠ η) :
    Tendsto (fun k : ℕ => fderiv ℝ (smoothAnnularTest α η k) X) atTop
      (𝓝 (innerSL ℝ (truncationGradient α X - truncationGradient η X))) := by
  simp_rw [(hasFDerivAt_smoothAnnularTest hα _ X).fderiv]
  have hlim : Tendsto (fun k : ℕ => annularSlope α η k (‖X‖ ^ 2) • ((2 : ℝ) • innerSL ℝ X))
      atTop (𝓝 ((if α ^ 2 < ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 < η ^ 2 then 1 / (2 * ‖X‖ ^ 2) else 0) •
        ((2 : ℝ) • innerSL ℝ X))) :=
    (tendsto_annularSlope α η (‖X‖ ^ 2)).smul tendsto_const_nhds
  simpa only [annularSlope_limit_clm hα hαη X hXa hXη] using hlim

theorem ae_tendsto_fderiv_smoothAnnularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    ∀ᵐ X : Plane ∂volume,
      Tendsto (fun k : ℕ => fderiv ℝ (smoothAnnularTest α η k) X) atTop
        (𝓝 (innerSL ℝ (truncationGradient α X - truncationGradient η X))) := by
  have hsphere (r : ℝ) : ∀ᵐ X : Plane ∂volume, ‖X‖ ≠ r := by
    change volume {X : Plane | ¬‖X‖ ≠ r} = 0
    have hset : {X : Plane | ¬‖X‖ ≠ r} = Metric.sphere (0 : Plane) r := by
      ext X
      simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_zero_right]
    rw [hset]
    exact Measure.addHaar_sphere volume (0 : Plane) r
  filter_upwards [hsphere α, hsphere η] with X hXa hXη
  exact tendsto_fderiv_smoothAnnularTest hα hαη X hXa hXη

private theorem tendsto_integral_annularSlope {α η a : ℝ} (hα : 0 < α) (hαη : α < η)
    (ha : α ^ 2 ≤ a) (haη : a ≤ η ^ 2) :
    Tendsto (fun k : ℕ => ∫ t in a..η ^ 2, annularSlope α η k t) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (η ^ 2 / a))) := by
  have hη : 0 < η := hα.trans hαη
  have hapos : 0 < a := (sq_pos_of_pos hα).trans_le ha
  have hdom : Tendsto (fun k : ℕ => ∫ t in Ioo a (η ^ 2), annularSlope α η k t) atTop
      (𝓝 (∫ t in Ioo a (η ^ 2), 1 / (2 * t))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => 1 / (2 * α ^ 2))
    · intro k
      exact (contDiff_annularSlope (η := η) hα k).continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro k
      apply ae_of_all
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (annularSlope_nonneg hα k t)]
      exact annularSlope_le hα k t
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hbetween : α ^ 2 < t ∧ t < η ^ 2 := ⟨ha.trans_lt ht.1, ht.2⟩
      simpa only [ite_eq_left hbetween] using tendsto_annularSlope α η t
  have hfun : (fun k : ℕ => ∫ t in a..η ^ 2, annularSlope α η k t) =
      (fun k : ℕ => ∫ t in Ioo a (η ^ 2), annularSlope α η k t) := by
    ext k
    rw [intervalIntegral.integral_of_le haη, integral_Ioc_eq_integral_Ioo]
  rw [hfun]
  convert hdom using 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haη]
  have heq : (fun t : ℝ => 1 / (2 * t)) = fun t => (1 / 2 : ℝ) * t⁻¹ := by
    ext t
    simp only [mul_inv_rev, one_div]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hapos (sq_pos_of_pos hη)]

/-- The smooth compact radial tests converge to the continuous representative at
every point, including the origin and both boundary circles. -/
theorem tendsto_smoothAnnularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    Tendsto (fun k : ℕ => smoothAnnularTest α η k X) atTop (𝓝 (annularTest α η X)) := by
  have hη : 0 < η := hα.trans hαη
  have hn := norm_nonneg X
  by_cases hx : η ≤ ‖X‖
  · have hxa : ¬‖X‖ ≤ α := by linarith
    have hxη : ¬‖X‖ < η := not_lt.mpr hx
    simp only [smoothAnnularTest_eq_zero_of_le hη.le _ hx, annularTest,
      ite_eq_right hxa, ite_eq_right hxη]
    exact tendsto_const_nhds
  · have hsq : ‖X‖ ^ 2 ≤ η ^ 2 := by nlinarith [not_le.mp hx]
    have hab : α ^ 2 ≤ η ^ 2 := by nlinarith
    have hconv := (tendsto_integral_annularSlope hα hαη
      (le_max_right (‖X‖ ^ 2) (α ^ 2)) (max_le hsq hab)).neg
    convert hconv using 1
    · ext k
      exact annularProfile_eq_neg_integral_max hα hαη.le k hsq
    · by_cases hxa : ‖X‖ ≤ α
      · have hsqα : ‖X‖ ^ 2 ≤ α ^ 2 := by nlinarith
        rw [annularTest, ite_eq_left hxa, max_eq_right hsqα,
          Real.log_div (pow_ne_zero 2 hη.ne') (pow_ne_zero 2 hα.ne'),
          Real.log_pow, Real.log_pow, Real.log_div hη.ne' hα.ne']
        congr 1
        ring
      · have hαsq : α ^ 2 ≤ ‖X‖ ^ 2 := by nlinarith [not_le.mp hxa]
        have hnpos : 0 < ‖X‖ := hα.trans (not_le.mp hxa)
        rw [annularTest, ite_eq_right hxa, ite_eq_left (not_le.mp hx), max_eq_left hαsq,
          Real.log_div (pow_ne_zero 2 hη.ne') (pow_ne_zero 2 hnpos.ne'),
          Real.log_pow, Real.log_pow, Real.log_div hη.ne' hnpos.ne']
        congr 1
        ring

/-- A packaged compact approximation with explicit common value and derivative
bounds, ready for dominated convergence against locally integrable fields. -/
theorem exists_smooth_annularTest_approximation {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    ∃ φ : ℕ → Plane → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
      (∀ k, HasCompactSupport (φ k)) ∧
      (∀ k X, η ≤ ‖X‖ → φ k X = 0 ∧ fderiv ℝ (φ k) X = 0) ∧
      (∀ k X, ‖φ k X‖ ≤ (η ^ 2 - α ^ 2) / (2 * α ^ 2)) ∧
      (∀ k X, ‖fderiv ℝ (φ k) X‖ ≤ η / α ^ 2) ∧
      (∀ X, Tendsto (fun k => φ k X) atTop (𝓝 (annularTest α η X))) ∧
      (∀ᵐ X : Plane ∂volume,
        Tendsto (fun k => fderiv ℝ (φ k) X) atTop
          (𝓝 (innerSL ℝ (truncationGradient α X - truncationGradient η X)))) := by
  refine ⟨smoothAnnularTest α η, contDiff_smoothAnnularTest hα,
    hasCompactSupport_smoothAnnularTest (hα.trans hαη).le, ?_,
    norm_smoothAnnularTest_le hα hαη, norm_fderiv_smoothAnnularTest_le hα hαη,
    tendsto_smoothAnnularTest hα hαη, ae_tendsto_fderiv_smoothAnnularTest hα hαη⟩
  intro k X hX
  exact ⟨smoothAnnularTest_eq_zero_of_le (hα.trans hαη).le k hX,
    fderiv_smoothAnnularTest_eq_zero_of_le hα (hα.trans hαη).le k hX⟩

end
end SineBetaDLR

end
