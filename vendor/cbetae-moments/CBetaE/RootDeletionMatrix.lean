/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AbsoluteVandermonde

/-! # Polynomial evaluation matrices used in the residue determinant -/

@[expose] public section

open Polynomial Finset

namespace CBetaE

theorem polynomial_eval_eq_sum_fin {n : ℕ} (p : ℝ[X]) (hp : p.natDegree < n) (x : ℝ) :
    p.eval x = ∑ i : Fin n, p.coeff i.val * x ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => p.coeff k * x ^ k) n, Polynomial.eval_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  have hpk : p.natDegree < k := by
    have hkn : ¬ k < p.natDegree + 1 := by simpa only [Finset.mem_range] using hk
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hpk, zero_mul]

/-- General evaluation/coefficient factorisation, allowing every column to have
any degree less than n. This extends the degree-ordered version in Mathlib. -/
theorem polynomial_eval_matrix_eq {n : ℕ} (v : Fin n → ℝ) (p : Fin n → ℝ[X])
    (hp : ∀ j, (p j).natDegree < n) :
    Matrix.of (fun i j => (p j).eval (v i)) = Matrix.vandermonde v *
      Matrix.of (fun (i j : Fin n) => (p j).coeff i.val) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.vandermonde_apply]
  rw [polynomial_eval_eq_sum_fin (p j) (hp j)]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- The polynomial with the j-th lower-row root omitted. -/
noncomputable def rootDeletionPolynomial {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X - C (y k))

noncomputable def rootDeletionCoefficientMatrix {n : ℕ} (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (rootDeletionPolynomial y j).coeff i.val

noncomputable def rootDeletionEvaluationMatrix {n : ℕ} (v y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (rootDeletionPolynomial y j).eval (v i)

theorem rootDeletionPolynomial_natDegree_lt {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    (rootDeletionPolynomial y j).natDegree < n := by
  simp only [rootDeletionPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hj := j.isLt
  omega

theorem rootDeletionEvaluationMatrix_eq {n : ℕ} (v y : Fin n → ℝ) :
    rootDeletionEvaluationMatrix v y = Matrix.vandermonde v * rootDeletionCoefficientMatrix y :=
  polynomial_eval_matrix_eq v (rootDeletionPolynomial y) (rootDeletionPolynomial_natDegree_lt y)

theorem rootDeletionEvaluationMatrix_self {n : ℕ} (y : Fin n → ℝ) :
    rootDeletionEvaluationMatrix y y = Matrix.diagonal (fun i => ∏ k ∈ Finset.univ.erase i, (y i - y k)) := by
  classical
  ext i j
  simp only [rootDeletionEvaluationMatrix, rootDeletionPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j; rw [ite_eq_left rfl]
  · rw [ite_eq_right hij]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)

theorem abs_det_rootDeletionCoefficientMatrix {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) :
    |(rootDeletionCoefficientMatrix y).det| = absoluteVandermonde y := by
  have h := congrArg Matrix.det (rootDeletionEvaluationMatrix_eq y y)
  rw [rootDeletionEvaluationMatrix_self, Matrix.det_diagonal, Matrix.det_mul] at h
  have ha := congrArg abs h
  rw [abs_mul, abs_det_vandermonde, Finset.abs_prod] at ha
  simp_rw [Finset.abs_prod] at ha
  rw [prod_abs_differences_erase] at ha
  exact mul_left_cancel₀ (absoluteVandermonde_pos hy).ne' (ha.symm.trans (pow_two _))

end CBetaE

end
