module

public import SineBetaTailTriviality.CriticalCollisionCutoff
import Mathlib.Tactic

@[expose] public section

open Set
open scoped ContDiff

namespace SineBetaTailTriviality

/-- The spatial factor of the compactly supported collision test. -/
noncomputable def collisionSpatialBump (R x : ℝ) : ℝ :=
  Real.smoothTransition (x + (R + 1)) * Real.smoothTransition (R + 1 - x)

theorem contDiff_collisionSpatialBump (R : ℝ) : ContDiff ℝ ∞ (collisionSpatialBump R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem collisionSpatialBump_nonneg (R x : ℝ) : 0 ≤ collisionSpatialBump R x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem collisionSpatialBump_le_one (R x : ℝ) : collisionSpatialBump R x ≤ 1 := by
  unfold collisionSpatialBump
  simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one (x + (R + 1)))
    (Real.smoothTransition.le_one (R + 1 - x)) (Real.smoothTransition.nonneg _) zero_le_one

theorem collisionSpatialBump_eq_one {R x : ℝ} (hx : x ∈ Icc (-R) R) : collisionSpatialBump R x = 1 := by
  unfold collisionSpatialBump
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem collisionSpatialBump_eq_zero_of_notMem {R x : ℝ} (hx : x ∉ Ioo (-(R + 1)) (R + 1)) :
    collisionSpatialBump R x = 0 := by
  have h := not_and_or.mp (show ¬ (-(R + 1) < x ∧ x < R + 1) from hx)
  unfold collisionSpatialBump
  rcases h with hl | hr
  · rw [Real.smoothTransition.zero_of_nonpos (show x + (R + 1) ≤ 0 by linarith [le_of_not_gt hl]), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show R + 1 - x ≤ 0 by linarith [le_of_not_gt hr]), mul_zero]

theorem hasCompactSupport_collisionSpatialBump (R : ℝ) : HasCompactSupport (collisionSpatialBump R) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(R + 1)) (R + 1)) isCompact_Icc
  intro x hx
  have hx' : x ∈ Ioo (-(R + 1)) (R + 1) := by
    by_contra h
    exact hx (collisionSpatialBump_eq_zero_of_notMem h)
  exact ⟨hx'.1.le, hx'.2.le⟩

theorem deriv_collisionSpatialBump (R x : ℝ) :
    deriv (collisionSpatialBump R) x =
      deriv Real.smoothTransition (x + (R + 1)) * Real.smoothTransition (R + 1 - x) -
        Real.smoothTransition (x + (R + 1)) * deriv Real.smoothTransition (R + 1 - x) := by
  have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hDiff : Differentiable ℝ Real.smoothTransition := hSmooth.differentiable (by simp)
  have hAdd : HasDerivAt (fun t : ℝ => t + (R + 1)) 1 x := (hasDerivAt_id x).add_const (R + 1)
  have hSub : HasDerivAt (fun t : ℝ => R + 1 - t) (-1) x := (hasDerivAt_id x).const_sub (R + 1)
  have hLeft := (hDiff (x + (R + 1))).hasDerivAt.comp x hAdd
  have hRight := (hDiff (R + 1 - x)).hasDerivAt.comp x hSub
  have h := (hLeft.mul hRight).deriv
  change deriv (collisionSpatialBump R) x = _ at h
  simpa [Function.comp_def, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, add_comm] using h

theorem exists_uniform_bound_collisionSpatialBump_deriv :
    ∃ C : ℝ, 0 < C ∧ ∀ R x, |deriv (collisionSpatialBump R) x| ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_pos_bound_smoothTransition_deriv
  refine ⟨2 * C, by positivity, fun R x => ?_⟩
  rw [deriv_collisionSpatialBump]
  apply (abs_sub _ _).trans
  simp only [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), two_mul]
  have hLeft := mul_le_mul (hBound (x + (R + 1))) (Real.smoothTransition.le_one (R + 1 - x))
    (Real.smoothTransition.nonneg _) hC.le
  have hRight := mul_le_mul (Real.smoothTransition.le_one (x + (R + 1))) (hBound (R + 1 - x))
    (abs_nonneg _) zero_le_one
  simpa only [mul_one, one_mul] using add_le_add hLeft hRight

end SineBetaTailTriviality

end
