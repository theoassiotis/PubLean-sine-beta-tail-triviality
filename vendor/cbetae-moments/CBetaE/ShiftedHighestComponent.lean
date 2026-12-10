/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PolynomialTopDegree

/-! # Highest homogeneous components of the shifted elementary operators -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem totalDegree_X_add_C_le {n : ℕ} (i : Fin n) (c : ℝ) :
    (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
  simpa only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, max_eq_left (by omega : 0 ≤ 1)] using
    MvPolynomial.totalDegree_add (MvPolynomial.X i) (MvPolynomial.C c)

theorem totalDegree_shiftedRowKernel_diag_le {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) (i : Fin n) :
    (shiftedRowKernel delta s i i).totalDegree ≤ n - 1 - i.val + if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_true, MvPolynomial.totalDegree_X_pow, le_refl]
  · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_false, add_zero]
    simpa using (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left (n - 1 - i.val) (totalDegree_X_add_C_le i delta))

theorem homogeneousComponent_shiftedRowKernel_diag {n : ℕ} (delta : ℝ)
    (s : Finset (Fin n)) (i : Fin n) :
    MvPolynomial.homogeneousComponent (n - 1 - i.val + if i ∈ s then 1 else 0)
        (shiftedRowKernel delta s i i) =
      MvPolynomial.X i ^ (n - 1 - i.val + if i ∈ s then 1 else 0) := by
  by_cases hi : i ∈ s
  · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_true]
    exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow i _)
  · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_false, add_zero]
    simpa only [mul_one, homogeneousComponent_X_add_C] using
      homogeneousComponent_pow_of_degree_le (MvPolynomial.X i + MvPolynomial.C delta)
        1 (n - 1 - i.val) (totalDegree_X_add_C_le i delta)

theorem homogeneousComponent_polynomialAlternation {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.homogeneousComponent d (polynomialAlternation p) =
      polynomialAlternation (MvPolynomial.homogeneousComponent d p) := by
  unfold polynomialAlternation
  rw [map_sum]
  apply sum_congr rfl
  intro e _
  rw [permutationSignPolynomial, MvPolynomial.homogeneousComponent_C_mul,
    MvPolynomial.rename_homogeneousComponent]

theorem homogeneousComponent_shiftedElementarySeed {n : ℕ} (delta : ℝ) (r d : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent ((∑ i : Fin n, (n - 1 - i.val)) + r + d)
        (shiftedElementarySeed delta r p) =
      (∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)) *
        (MvPolynomial.esymm (Fin n) ℝ r * MvPolynomial.homogeneousComponent d p) := by
  rw [shiftedElementarySeed_eq, map_sum, MvPolynomial.esymm, sum_mul, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hc : s.card = r := (mem_powersetCard.mp hs).2
  let a : Fin n → ℕ := fun i => (n - 1 - i.val) + if i ∈ s then 1 else 0
  have ha : (∑ i, a i) = (∑ i : Fin n, (n - 1 - i.val)) + r := by
    simp [a, sum_add_distrib, hc]
  rw [← ha, homogeneousComponent_mul_of_degree_le _ _ _ _
    (totalDegree_prod_le univ (fun i => shiftedRowKernel delta s i i) a
      (fun i _ => totalDegree_shiftedRowKernel_diag_le delta s i))
    ((totalDegree_subsetShift_le s p).trans hp),
    homogeneousComponent_prod_of_degree_le univ (fun i => shiftedRowKernel delta s i i) a
      (fun i _ => totalDegree_shiftedRowKernel_diag_le delta s i), homogeneousComponent_subsetShift s p d hp]
  simp_rw [show ∀ i, MvPolynomial.homogeneousComponent (a i) (shiftedRowKernel delta s i i) =
      MvPolynomial.X i ^ a i from fun i => homogeneousComponent_shiftedRowKernel_diag delta s i]
  have hprod : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ a i) =
      (∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)) * ∏ i ∈ s, MvPolynomial.X i := by
    simp only [a, pow_add, prod_mul_distrib]
    congr 1
    simp only [pow_ite, pow_one, pow_zero, prod_ite_mem, univ_inter]
  rw [hprod]
  ring

/-- The highest homogeneous part of the shifted operator is ordinary
multiplication by the elementary symmetric polynomial. -/
theorem homogeneousComponent_shiftedElementaryOperator {n : ℕ} (delta : ℝ) (r d : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (hp : p.val.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent (r + d) (shiftedElementaryOperator delta r p).val =
      MvPolynomial.esymm (Fin n) ℝ r * MvPolynomial.homogeneousComponent d p.val := by
  have hsym : (MvPolynomial.esymm (Fin n) ℝ r * MvPolynomial.homogeneousComponent d p.val).IsSymmetric := by
    intro e
    rw [map_mul, MvPolynomial.rename_esymm, MvPolynomial.rename_homogeneousComponent, p.property e]
  have he := congrArg (MvPolynomial.homogeneousComponent ((∑ i : Fin n, (n - 1 - i.val)) + (r + d)))
    (shiftedElementaryOperator_spec delta r p)
  rw [homogeneousComponent_polynomialAlternation, ← Nat.add_assoc,
    homogeneousComponent_shiftedElementarySeed delta r d p.val hp,
    polynomialAlternation_mul_symmetric _ _ hsym] at he
  have hv : polynomialAlternation (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
      circularVandermonde n := by
    simpa only [MvPolynomial.C_0, add_zero] using polynomialAlternation_staircase (n := n) 0
  rw [hv, Nat.add_assoc, homogeneousComponent_mul_of_degree_le _ _ _ _
    (isHomogeneous_circularVandermonde n).totalDegree_le
    ((totalDegree_shiftedElementaryOperator_le delta r p).trans (by omega)),
    MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_circularVandermonde n)] at he
  exact mul_left_cancel₀ (circularVandermonde_ne_zero n) he.symm

end CBetaE

end
