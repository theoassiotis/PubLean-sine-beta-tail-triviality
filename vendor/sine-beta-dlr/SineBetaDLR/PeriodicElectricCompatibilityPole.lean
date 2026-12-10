module

public import SineBetaDLR.CoulombTruncation
public import SineBetaDLR.EnergyPairing
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The ordinary logarithmic pole field with a totalized value at its centre. -/
def planarLogPoleField (A : Plane) (X : Plane) : Plane :=
  -(‖X - A‖ ^ 2)⁻¹ • (X - A)

theorem locallyLq_planarLogPoleField {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) (A : Plane) :
    LocallyLq q (planarLogPoleField A) := by
  intro r hr
  let ε := r + ‖A‖ + 1
  have hglob : MemLp (fun X : Plane => truncationGradient ε (X - A)) (ENNReal.ofReal q) volume := by
    simpa only [Function.comp_def, ← sub_eq_add_neg] using
      (memLp_truncationGradient ε hq hq₂).comp_measurePreserving
        (measurePreserving_add_right (volume : Measure Plane) (-A))
  refine (hglob.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
  have hX' : ‖X‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
  have hlt : ‖X - A‖ < ε := (norm_sub_le X A).trans_lt (by dsimp [ε]; linarith)
  simp [planarLogPoleField, truncationGradient, hlt]

theorem hasFDerivAt_neg_log_norm_sub {A X : Plane} (hX : X ≠ A) :
    HasFDerivAt (fun Y : Plane => -Real.log ‖Y - A‖) (innerSL ℝ (planarLogPoleField A X)) X := by
  have helper (Y : Plane) (hY : Y ≠ 0) :
      HasFDerivAt (fun Z : Plane => -Real.log ‖Z‖) (innerSL ℝ (-(‖Y‖ ^ 2)⁻¹ • Y)) Y := by
    have h := ((hasStrictFDerivAt_norm_sq Y).hasFDerivAt.log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hY))).const_mul (-(1 / 2 : ℝ))
    convert h using 1
    · funext Z
      rw [Real.log_pow]
      ring
    · ext V
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_smul_left]
      ring
  simpa only [planarLogPoleField, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (helper (X - A) (sub_ne_zero.mpr hX)).comp X ((hasFDerivAt_id X).sub_const A)

/-- Against a compact test a full ordinary pole contributes exactly its charge.
A large auxiliary truncation puts its compensating circle outside the test. -/
theorem integral_fderiv_planarLogPoleField {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hS : HasCompactSupport φ) (A : Plane) :
    (∫ X, fderiv ℝ φ X (planarLogPoleField A X)) = 2 * Real.pi * φ A := by
  obtain ⟨r, hr, hSupp⟩ := hS.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  let ε := r + ‖A‖ + 1
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcut : (∫ X, fderiv ℝ φ X (planarLogPoleField A X)) =
      ∫ X, fderiv ℝ φ X (truncationGradient ε (X - A)) := by
    apply integral_congr_ae
    filter_upwards with X
    by_cases hX : X ∈ tsupport φ
    · have hX' : ‖X‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hX
      have hlt : ‖X - A‖ < ε := (norm_sub_le X A).trans_lt (by dsimp [ε]; linarith)
      simp [planarLogPoleField, truncationGradient, hlt]
    · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hX]
  have hcircle : (∫ Y, φ (Y + A) ∂truncationCircleMeasure ε) = 0 := by
    rw [← integral_zero (α := Plane) (G := ℝ) (μ := truncationCircleMeasure ε)]
    apply integral_congr_ae
    filter_upwards [ae_truncationCircleMeasure_norm ε] with Y hY
    apply image_eq_zero_of_notMem_tsupport
    intro hYA
    have hR : ‖Y + A‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hYA
    have hineq := norm_sub_le (Y + A) A
    rw [add_sub_cancel_right, hY, abs_of_pos hε] at hineq
    dsimp [ε] at hineq
    linarith
  rw [hcut, integral_fderiv_shifted_truncationGradient hφ hε A, hcircle, sub_zero]

end

end SineBetaDLR

end
