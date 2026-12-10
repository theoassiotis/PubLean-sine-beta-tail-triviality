module

public import SineBetaMom.FiniteJacobiCanonicalRealL2

@[expose] public section

open Matrix
open scoped BigOperators

namespace SineBetaMom

theorem finiteJacobiCanonicalStep_im_zero (x y t : ℝ) (i j : Fin 2) :
    (finiteJacobiCanonicalStep x y (t : ℂ) i j).im = 0 := by
  unfold finiteJacobiCanonicalStep
  fin_cases i <;> fin_cases j <;>
    simp [finiteJacobiXInv, finiteJacobiX, finiteJacobiRotation, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem finiteJacobiDiracNode_im_zero (γ : ℕ → ℂ) (t : ℝ) (k : ℕ) (i : Fin 2) :
    (finiteJacobiDiracNode γ (t : ℂ) k i).im = 0 := by
  induction k generalizing i with
  | zero => fin_cases i <;> simp [finiteJacobiDiracNode]
  | succ k ih =>
    rw [finiteJacobiDiracNode]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.add_im, Complex.mul_im,
      finiteJacobiCanonicalStep_im_zero, zero_mul, zero_add]
    rw [ih 0, ih 1]
    simp

theorem finiteJacobiSecular_im_zero (γ : ℕ → ℂ) (N : ℕ) (z : ℝ) :
    (finiteJacobiSecular γ N (z : ℂ)).im = 0 := by
  have hCast : (z : ℂ) / (2 * (N : ℂ)) = ((z / (2 * (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  unfold finiteJacobiSecular
  rw [hCast]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
    finiteJacobiDiracNode_im_zero, zero_mul, mul_zero, add_zero, sub_zero]

/-- The real endpoint pairing is exactly the same normalized secular
function, evaluated at a real spectral parameter. -/
theorem finiteJacobiCanonicalReal_right_pairing_eq_re (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    finiteJacobiCanonicalReal γ N z 1 ⬝ᵥ
      (diracJ *ᵥ diracRightBoundary (finiteJacobiDiracPath γ N).endpoint) =
        (finiteJacobiSecular γ N (z : ℂ)).re := by
  rw [finiteJacobiSecular_eq_path_boundary_pairing hN]
  simp [finiteJacobiCanonicalReal, finiteJacobiDiracPath, finiteJacobiRightBoundary,
    diracRightBoundary, finiteJacobiJ, diracJ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Complex.mul_re]

theorem finiteJacobiCanonicalReal_right_pairing_eq_zero_iff (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (_hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    finiteJacobiCanonicalReal γ N z 1 ⬝ᵥ
      (diracJ *ᵥ diracRightBoundary (finiteJacobiDiracPath γ N).endpoint) = 0 ↔
        finiteJacobiSecular γ N (z : ℂ) = 0 := by
  rw [finiteJacobiCanonicalReal_right_pairing_eq_re γ hN z]
  constructor
  · intro h
    exact Complex.ext h (finiteJacobiSecular_im_zero γ N z)
  · intro h
    rw [h]
    rfl

end SineBetaMom

end
