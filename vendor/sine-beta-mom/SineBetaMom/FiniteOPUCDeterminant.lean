module

public import SineBetaMom.FiniteOPUCOrthogonality
public import SineBetaMom.SpectralMeasureDeterminant
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

open Polynomial
open scoped BigOperators Matrix Polynomial

namespace SineBetaMom

/-- Orthogonal monic polynomials diagonalize the atomic moment matrix by a
change of basis with determinant one. -/
theorem det_atomicMomentMatrix_eq_opucNormSq_prod {N : ℕ} {z : Fin N → ℂ}
    (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.of fun i j : Fin N => ∑ k, star (z k) ^ i.val * (w k : ℂ) * (z k) ^ j.val).det =
      (((∏ i : Fin N, atomicPolynomialNormSq z w (finiteOPUCPolynomial z w i.val)) : ℝ) : ℂ) := by
  classical
  let P (i : Fin N) := finiteOPUCPolynomial z w i.val
  let V := Matrix.vandermonde z
  let W := Matrix.diagonal fun k => (w k : ℂ)
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k i => (P i).eval (z k)
  have hMonic (i : Fin N) : IsMonicOfDegree (P i) i.val := finiteOPUCPolynomial_isMonicOfDegree z w i.val
  have hBdet : B.det = V.det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z P
      (fun i => (hMonic i).natDegree_eq) (fun i => (hMonic i).monic)).symm
  have hBGram : Bᴴ * (W * B) =
      Matrix.diagonal (fun i => (atomicPolynomialNormSq z w (P i) : ℂ)) := by
    ext i j
    have hI : (Bᴴ * (W * B)) i j = atomicPolynomialInner z w (P i) (P j) := by
      simp [B, W, Matrix.mul_apply, Matrix.diagonal_apply, atomicPolynomialInner, mul_assoc]
    rw [hI, Matrix.diagonal_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne]
      exact finiteOPUCPolynomial_orthogonal hUnit hDistinct hw j.isLt.le
        (show (P i).natDegree < j.val by rw [(hMonic i).natDegree_eq]; exact hij)
    · rw [ite_eq_left rfl, atomicPolynomialInner_self]
    · rw [ite_eq_right hji.ne', ← atomicPolynomialInner_star_swap z w (P j) (P i)]
      have hOrt : atomicPolynomialInner z w (P j) (P i) = 0 :=
        finiteOPUCPolynomial_orthogonal hUnit hDistinct hw i.isLt.le
          (show (P j).natDegree < i.val by rw [(hMonic j).natDegree_eq]; exact hji)
      rw [hOrt, star_zero]
  have hVGram : (Matrix.of fun i j : Fin N => ∑ k, star (z k) ^ i.val * (w k : ℂ) * (z k) ^ j.val) =
      Vᴴ * (W * V) := by
    ext i j
    simp [V, W, Matrix.mul_apply, Matrix.vandermonde, Matrix.diagonal_apply, mul_assoc]
  rw [hVGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.ofReal_prod]
  calc
    _ = (Bᴴ * (W * B)).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hBdet]
    _ = _ := by rw [hBGram, Matrix.det_diagonal]

private theorem prod_prefixProducts_eq_prod_powers {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∏ i ∈ Finset.range N, ∏ j ∈ Finset.range i, f j) =
      ∏ j ∈ Finset.range N, (f j) ^ (N - 1 - j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, ← Finset.prod_mul_distrib, Finset.prod_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← pow_succ]
    congr 1
    have hj' := Finset.mem_range.mp hj
    omega

/-- The atomic Toeplitz determinant as the product of Szegő norm factors,
with the raw mass retained. -/
theorem det_atomicMomentMatrix_eq_mass_pow_mul_verblunsky_prod {N : ℕ} {z : Fin N → ℂ}
    (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.of fun i j : Fin N => ∑ k, star (z k) ^ i.val * (w k : ℂ) * (z k) ^ j.val).det =
      ((((∑ i, w i) ^ N *
        ∏ j ∈ Finset.range (N - 1), (1 - ‖finiteVerblunsky z w j‖ ^ 2) ^ (N - 1 - j)) : ℝ) : ℂ) := by
  rw [det_atomicMomentMatrix_eq_opucNormSq_prod hUnit hDistinct hw]
  congr 1
  let f := fun j => 1 - ‖finiteVerblunsky z w j‖ ^ 2
  have hPrefix :
      (∏ i : Fin N, atomicPolynomialNormSq z w (finiteOPUCPolynomial z w i.val)) =
        (∑ i, w i) ^ N * ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range i, f j := by
    calc
      _ = ∏ i : Fin N, (∑ k, w k) * ∏ j ∈ Finset.range i.val, f j :=
        Finset.prod_congr rfl fun i _ =>
          finiteOPUC_normSq_eq_mass_mul_prod hUnit hDistinct hw i.val i.isLt.le
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.range i, f j)]
  rw [hPrefix, prod_prefixProducts_eq_prod_powers]
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.prod_range_succ]
    simp [f]

theorem det_atomicMomentMatrix_eq_verblunsky_prod {N : ℕ} {z : Fin N → ℂ}
    (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (hwSum : ∑ i, w i = 1) :
    (Matrix.of fun i j : Fin N => ∑ k, star (z k) ^ i.val * (w k : ℂ) * (z k) ^ j.val).det =
      (((∏ j ∈ Finset.range (N - 1), (1 - ‖finiteVerblunsky z w j‖ ^ 2) ^ (N - 1 - j)) : ℝ) : ℂ) := by
  rw [det_atomicMomentMatrix_eq_mass_pow_mul_verblunsky_prod hUnit hDistinct hw,
    hwSum, one_pow, one_mul]

/-- Killip–Nenciu Lemma 4.1 for a finite probability measure on distinct
unit-circle nodes. -/
theorem killipNenciu_lemma4_1_atomic {N : ℕ} {z : Fin N → ℂ}
    (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (hwSum : ∑ i, w i = 1) :
    (∏ i, w i) * pairProduct (fun i j => ‖z i - z j‖ ^ 2) =
      ∏ j ∈ Finset.range (N - 1), (1 - ‖finiteVerblunsky z w j‖ ^ 2) ^ (N - 1 - j) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← det_atomicMomentMatrix z w,
    det_atomicMomentMatrix_eq_verblunsky_prod hUnit hDistinct hw hwSum]

/-- The determinant identity in the principal radian chart used by the
finite ensemble laws. -/
theorem killipNenciu_lemma4_1_circular {N : ℕ} {θ : Angles N}
    (hθ : ∀ i, θ i ∈ angleInterval) (hDistinct : Function.Injective θ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (hwSum : ∑ i, w i = 1) :
    (∏ i, w i) * circularWeight 2 θ =
      ∏ j ∈ Finset.range (N - 1),
        (1 - ‖finiteVerblunsky (fun i => unitPoint (θ i)) w j‖ ^ 2) ^ (N - 1 - j) := by
  have hNodes : Function.Injective (fun i => unitPoint (θ i)) := fun i j h =>
    hDistinct (unitPoint_injOn (hθ i) (hθ j) h)
  simpa only [circularWeight, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using
    killipNenciu_lemma4_1_atomic (fun i => norm_unitPoint (θ i)) hNodes hw hwSum

/-- Lemma 4.1 applied in the raw-weight chart. The denominator compensates for
the N powers of total mass in the finite Toeplitz determinant. -/
theorem killipNenciu_lemma4_1_circular_normalized {N : ℕ} (hN : 0 < N) {θ : Angles N}
    (hθ : ∀ i, θ i ∈ angleInterval) (hDistinct : Function.Injective θ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    ((∏ i, w i) * circularWeight 2 θ) / (∑ i, w i) ^ N =
      ∏ j ∈ Finset.range (N - 1),
        (1 - ‖finiteVerblunsky (fun i => unitPoint (θ i)) w j‖ ^ 2) ^ (N - 1 - j) := by
  let z := fun i => unitPoint (θ i)
  have hNodes : Function.Injective z := fun i j h =>
    hDistinct (unitPoint_injOn (hθ i) (hθ j) h)
  have hM : 0 < ∑ i, w i := by
    exact Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  apply (div_eq_iff (pow_ne_zero _ hM.ne')).mpr
  let F := ∏ j ∈ Finset.range (N - 1), (1 - ‖finiteVerblunsky z w j‖ ^ 2) ^ (N - 1 - j)
  change (∏ i, w i) * circularWeight 2 θ = F * (∑ i, w i) ^ N
  rw [mul_comm F]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  have hSpec : pairProduct (fun i j => ‖z i - z j‖ ^ 2) = circularWeight 2 θ := by
    simp only [z, circularWeight, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  rw [← hSpec, ← det_atomicMomentMatrix z w,
    det_atomicMomentMatrix_eq_mass_pow_mul_verblunsky_prod (fun i => norm_unitPoint (θ i)) hNodes hw]

end SineBetaMom

end
