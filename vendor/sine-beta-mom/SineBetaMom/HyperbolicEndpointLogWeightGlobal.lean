module

public import SineBetaMom.HyperbolicEndpointLogWeightLogHeight
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Set

namespace SineBetaMom

private theorem abs_sub_le_of_hasDerivAt_abs_le {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hC : ∀ t, |f' t| ≤ C) (s t : ℝ) :
    |f t-f s| ≤ C * |t-s| := by
  have hD (r : ℝ) (_ : r ∈ (univ : Set ℝ)) : DifferentiableAt ℝ f r := (hf r).differentiableAt
  have hB (r : ℝ) (_ : r ∈ (univ : Set ℝ)) : ‖deriv f r‖ ≤ C := by
    rw [(hf r).deriv, Real.norm_eq_abs]
    exact hC r
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le hD hB
    (mem_univ s) (mem_univ t)

/-- The entire log-likelihood increment is bounded linearly for arbitrary
horizontal and log-height displacements, including large Gaussian jumps. -/
theorem abs_log_hyperbolicEndpointWeight_step_exp_le {q δ x y : ℝ} (hy : 0 < y) (a v : ℝ) :
    |Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp v) /
      hyperbolicEndpointWeight q δ x y)| ≤ (|δ| + |δ+1|)*(|a|+|v|) := by
  let C := |δ| + |δ+1|
  let F (u : ℝ) := Real.log (hyperbolicEndpointWeight q δ (x+y*u) y)
  let G (u : ℝ) := Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp u))
  have hF (u : ℝ) : HasDerivAt F (hyperbolicEndpointThetaX q δ (x+y*u) y) u := by
    have hu : HasDerivAt (fun r : ℝ => x+y*r) y u := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul y).const_add x
    have h := (hasDerivAt_log_hyperbolicEndpointWeight_x (q := q) (δ := δ) (x := x+y*u) hy).scomp u hu
    simpa only [F, hyperbolicEndpointThetaX, Function.comp_def, smul_eq_mul] using h
  have hG (u : ℝ) : HasDerivAt G (hyperbolicEndpointThetaY q δ (x+y*a) (y*Real.exp u)) u := by
    have hu := (Real.hasDerivAt_exp u).const_mul y
    have h := (hasDerivAt_log_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x+y*a)
      (mul_pos hy (Real.exp_pos u))).scomp u hu
    simpa only [G, hyperbolicEndpointThetaY, Function.comp_def, smul_eq_mul] using h
  have hFX (u : ℝ) : |hyperbolicEndpointThetaX q δ (x+y*u) y| ≤ C :=
    (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (hyperbolicEndpointThetaY q δ (x+y*u) y)))).trans
      (hyperbolicEndpointTheta_euclidean_le hy)
  have hGY (u : ℝ) : |hyperbolicEndpointThetaY q δ (x+y*a) (y*Real.exp u)| ≤ C :=
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg
      (hyperbolicEndpointThetaX q δ (x+y*a) (y*Real.exp u))))).trans
      (hyperbolicEndpointTheta_euclidean_le (mul_pos hy (Real.exp_pos u)))
  have hStepF := abs_sub_le_of_hasDerivAt_abs_le hF hFX 0 a
  have hStepG := abs_sub_le_of_hasDerivAt_abs_le hG hGY 0 v
  have hEq : Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp v) /
      hyperbolicEndpointWeight q δ x y) = (G v-G 0)+(F a-F 0) := by
    rw [Real.log_div (hyperbolicEndpointWeight_pos q δ (x+y*a) (mul_pos hy (Real.exp_pos v))).ne'
      (hyperbolicEndpointWeight_pos q δ x hy).ne']
    simp only [F,G,Real.exp_zero,mul_one,mul_zero,add_zero]
    ring
  rw [hEq]
  calc
    _ ≤ |G v-G 0|+|F a-F 0| := abs_add_le _ _
    _ ≤ C*|v|+C*|a| := add_le_add (by simpa only [sub_zero] using hStepG)
      (by simpa only [sub_zero] using hStepF)
    _ = _ := by dsimp only [C]; ring

/-- The log of the full stopped-history likelihood is exactly the sum of
the one-step log ratios on any mesh with positive heights. -/
theorem sum_log_hyperbolicEndpointWeight_ratio (q δ : ℝ) (x y : ℕ → ℝ)
    (hy : ∀ j, 0 < y j) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.log (hyperbolicEndpointWeight q δ (x (j+1)) (y (j+1)) /
      hyperbolicEndpointWeight q δ (x j) (y j))) =
      Real.log (hyperbolicEndpointWeight q δ (x n) (y n) /
        hyperbolicEndpointWeight q δ (x 0) (y 0)) := by
  let w (j : ℕ) := hyperbolicEndpointWeight q δ (x j) (y j)
  have hw (j : ℕ) : w j ≠ 0 := (hyperbolicEndpointWeight_pos q δ (x j) (hy j)).ne'
  change (∑ j ∈ Finset.range n, Real.log (w (j+1) / w j)) = Real.log (w n / w 0)
  simp_rw [Real.log_div (hw _) (hw _)]
  exact Finset.sum_range_sub (fun j => Real.log (w j)) n

end SineBetaMom

end
