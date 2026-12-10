/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ResidueDerivative
public import CBetaE.RootDeletionMatrix

/-! # The Vandermonde quotient is the absolute residue Jacobian -/

@[expose] public section

open Finset Polynomial

namespace CBetaE

theorem residueDerivativeMatrix_eq_scaled_evaluation {n : ℕ} (z : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) :
    residueDerivativeMatrix z y = Matrix.of (fun i j =>
      -(∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k))⁻¹ *
        rootDeletionEvaluationMatrix (fun i : Fin n => z i.castSucc) y i j) := by
  ext i j
  simp only [residueDerivativeMatrix, Matrix.of_apply, rootDeletionEvaluationMatrix,
    rootDeletionPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem abs_det_residueDerivativeMatrix {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) {y : Fin n → ℝ} (hy : Function.Injective y) :
    |(residueDerivativeMatrix z y).det| = absoluteVandermonde y / absoluteVandermonde z := by
  have hhead : Function.Injective (fun i : Fin n => z i.castSucc) := by
    intro i j he
    exact Fin.castSucc_inj.mp (hz.injective he)
  have hH : 0 < absoluteVandermonde (fun i : Fin n => z i.castSucc) := absoluteVandermonde_pos hhead
  have hZ : 0 < absoluteVandermonde z := absoluteVandermonde_pos hz.injective
  rw [residueDerivativeMatrix_eq_scaled_evaluation, Matrix.det_mul_column,
    rootDeletionEvaluationMatrix_eq, Matrix.det_mul, abs_mul, abs_mul,
    abs_det_vandermonde, abs_det_rootDeletionCoefficientMatrix hy, Finset.abs_prod]
  simp only [abs_neg, abs_inv]
  rw [Finset.prod_inv_distrib]
  have he : (∏ i : Fin n, |∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k)|) =
      absoluteVandermonde (fun i : Fin n => z i.castSucc) * absoluteVandermonde z := by
    simp_rw [Finset.abs_prod]
    exact prod_abs_upper_denominator_head z
  rw [he]
  field_simp [hH.ne', hZ.ne']

theorem abs_det_residueDerivative {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    {y : Fin n → ℝ} (hy : Function.Injective y) :
    |(residueDerivative z hz y).det| = absoluteVandermonde y / absoluteVandermonde z := by
  change |LinearMap.det (residueDerivative z hz y).toLinearMap| = _
  rw [← LinearMap.det_toMatrix', residueDerivative_toMatrix]
  exact abs_det_residueDerivativeMatrix hz hy

end CBetaE

end
