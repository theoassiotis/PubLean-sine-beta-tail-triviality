/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.LatticeEquivalence
public import CBetaE.AffineCompressionBalls
import Mathlib.Tactic.Linarith

/-! # Disjoint interior balls attached to distinct constrained lattice samples -/

@[expose] public section

namespace CBetaE.Continuous

theorem dist_lineMap_common_endpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y c : E) (eps : ℝ) :
    dist (AffineMap.lineMap x c eps) (AffineMap.lineMap y c eps) =
      |1 - eps| * dist x y := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    dist_eq_norm]

theorem scaledCoordinates_separated {N k q : ℕ} (hN : 0 < N)
    {z w : FreeIndex k q → ℤ} (hzw : z ≠ w) :
    1 / (N : ℝ) ≤ dist (scaledCoordinates N z) (scaledCoordinates N w) := by
  classical
  have hi : ∃ i, z i ≠ w i := by
    by_contra h
    push Not at h
    exact hzw (funext h)
  obtain ⟨i, hi⟩ := hi
  have hgap : (1 : ℝ) ≤ |(z i : ℝ) - w i| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have hh : (z i : ℝ) + 1 ≤ (w i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      rw [abs_of_nonpos (by linarith : (z i : ℝ) - w i ≤ 0)]
      linarith
    · have hh : (w i : ℝ) + 1 ≤ (z i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      rw [abs_of_nonneg (by linarith : 0 ≤ (z i : ℝ) - w i)]
      linarith
  have hN' : (0 : ℝ) < N := by positivity
  calc
    1 / (N : ℝ) ≤ dist (scaledCoordinates N z i) (scaledCoordinates N w i) := by
      simp only [scaledCoordinates, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN']
      exact div_le_div_of_nonneg_right hgap hN'.le
    _ ≤ _ := dist_le_pi_dist _ _ i

theorem compressed_samples_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 2)
    (x y c : E) (hxy : eps ≤ dist x y) :
    eps / 2 ≤ dist (AffineMap.lineMap x c eps) (AffineMap.lineMap y c eps) := by
  rw [dist_lineMap_common_endpoint, abs_of_nonneg (by linarith : 0 ≤ 1 - eps)]
  have h1 := mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ 1 - eps)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - eps) heps.le
  nlinarith

/-- The balls can be chosen disjoint even after moving every grid point towards
the common strict interior point. No boundary samples are discarded. -/
theorem compressed_grid_balls_disjoint {N k q : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : r ≤ 1 / 8) {z w : GridPoint N k q} (hzw : z ≠ w) :
    Disjoint
      (Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N))
      (Metric.closedBall (compress k q (1 / N) (scaledCoordinates N w.val)) (r / N)) := by
  have hNp : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have heps : (0 : ℝ) < 1 / N := by positivity
  have heps' : (1 : ℝ) / N ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hN
  have hval : z.val ≠ w.val := by intro h; exact hzw (Subtype.ext h)
  have hs := compressed_samples_separated heps heps'
    (scaledCoordinates N z.val) (scaledCoordinates N w.val) (centre k q)
    (scaledCoordinates_separated hNp hval)
  apply Metric.closedBall_disjoint_closedBall
  have hr' : r / (N : ℝ) ≤ (1 / 8 : ℝ) / N := div_le_div_of_nonneg_right hr hNr.le
  rw [show (1 / 8 : ℝ) / N = (1 / (N : ℝ)) / 8 by ring] at hr'
  change r / (N : ℝ) + r / N < dist (AffineMap.lineMap _ _ _) (AffineMap.lineMap _ _ _)
  nlinarith

end CBetaE.Continuous

end
