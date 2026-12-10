module

public import SineBetaMom.ConfluentVandermonde
public import SineBetaMom.FiniteLaws
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SineBetaMom

variable {n : ℕ}

/-- Laurent moment differentials with rows indexed by atoms. In each atom
block, the first row differentiates its weight and the second its angle. -/
noncomputable def spectralLaurentJacobian (r : ℤ) (z : Fin n → ℂ) (w : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.of fun i j =>
    let k : ℤ := (finProdFinEquiv j).val + r
    if i.2 = 0 then z i.1 ^ k
    else (w i.1 : ℂ) * Complex.I * (k : ℂ) * z i.1 ^ k

private noncomputable def laurentBlock (r : ℤ) (z : ℂ) (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then z^r else 0)
    else (if j = 0 then (w : ℂ) * Complex.I * (r : ℂ) * z^r
      else (w : ℂ) * Complex.I * z^(r+1))

private theorem laurentBlock_det (r : ℤ) (z : ℂ) (w : ℝ) (hz : ‖z‖ = 1) :
    ‖(laurentBlock r z w).det‖ = |w| := by
  rw [Matrix.det_fin_two]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [laurentBlock, h, norm_zpow, hz, Complex.norm_real, Real.norm_eq_abs]

private theorem spectralLaurentJacobian_factor (r : ℤ) (z : Fin n → ℂ) (w : Fin n → ℝ)
    (hz : ∀ i, z i ≠ 0) :
    spectralLaurentJacobian r z w =
      ((Matrix.blockDiagonal fun i => laurentBlock r (z i) (w i)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) * confluentVandermonde z := by
  classical
  ext i j
  obtain ⟨i,a⟩ := i
  let k := (finProdFinEquiv j).val
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [spectralLaurentJacobian, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  rotate_left
  · intro d _ hd
    simp [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hd)]
  · simp
  change (if a = 0 then z i ^ ((k : ℤ) + r) else
    (w i : ℂ) * Complex.I * (((k : ℤ) + r : ℤ) : ℂ) * z i ^ ((k : ℤ) + r)) =
    ∑ b : Fin 2, (Matrix.blockDiagonal fun j => laurentBlock r (z j) (w j)) (a,i) (b,i) *
      (if b = 0 then z i ^ k else (k : ℂ) * z i ^ (k - 1))
  simp only [Fin.sum_univ_two, Matrix.blockDiagonal_apply_eq, laurentBlock, Matrix.of_apply,
    ite_true, hne, ite_false]
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · simp only [ite_true, zero_mul, add_zero]
    rw [zpow_add₀ (hz i), zpow_natCast, mul_comm]
  · simp only [hne, ite_false, Int.cast_add, Int.cast_natCast]
    cases k with
    | zero => simp
    | succ k =>
      rw [zpow_add₀ (hz i), zpow_natCast, zpow_add₀ (hz i), zpow_one]
      simp only [Nat.succ_sub_one, pow_succ]
      ring

/-- Determinant of the complex Laurent moment derivative, in absolute
value. This uses unconstrained weight coordinates, including total mass. -/
theorem norm_det_spectralLaurentJacobian (r : ℤ) (z : Fin n → ℂ) (w : Fin n → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) :
    ‖(spectralLaurentJacobian r z w).det‖ =
      (∏ i, |w i|) * (∏ i : Fin n, ∏ j ∈ Iio i, ‖z i - z j‖^4) := by
  have hzne (i : Fin n) : z i ≠ 0 := by
    intro h
    have hi := hz i
    simp [h] at hi
  rw [spectralLaurentJacobian_factor r z w hzne, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, det_confluentVandermonde,
    norm_mul, norm_prod, norm_prod]
  simp only [laurentBlock_det _ _ _ (hz _), norm_prod, norm_pow]

end SineBetaMom

end
