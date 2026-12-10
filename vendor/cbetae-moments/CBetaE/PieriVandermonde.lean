/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Coeff

/-! # Simultaneous subset shifts of the Vandermonde determinant

Translation is triangular on the monomial basis. Multilinearity therefore
gives an arbitrary-rank, all-subset generating identity, including coincident
nodes. This is an algebraic ingredient, not the Jack Pieri rule.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

/-- The determinant after independently choosing a uniform shift in each row. -/
theorem sum_shifted_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (theta t : R) :
    (∑ s : Finset (Fin n), t ^ s.card *
      (Matrix.vandermonde (fun i => x i + if i ∈ s then theta else 0)).det) =
      (1 + t) ^ n * (Matrix.vandermonde x).det := by
  let p : Fin n → R[X] := fun j => X ^ j.val + C t * (X + C theta) ^ j.val
  have hdeg (j : Fin n) : (p j).natDegree ≤ j.val := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_X_pow_le _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (by
          simpa only [Polynomial.natDegree_add_C, Nat.mul_one] using
            Nat.mul_le_mul_left j.val (Polynomial.natDegree_X_le (R := R))))
  have hdiag (j : Fin n) : (p j).coeff j.val = 1 + t := by
    simp [p, Polynomial.coeff_X_add_C_pow]
  have hdet : (Matrix.of (fun i j : Fin n => (p j).eval (x i))).det =
      (1 + t) ^ n * (Matrix.vandermonde x).det := by
    rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p hdeg,
      Matrix.det_mul, Matrix.det_of_isUpperTriangular
        (Matrix.matrixOfPolynomials_isUpperTriangular p hdeg)]
    simp only [Matrix.of_apply, hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_comm _ _
  have hmulti := (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).map_add_univ
    (fun i j => t * (x i + theta) ^ j.val) (fun i j => x i ^ j.val)
  have hterm (s : Finset (Fin n)) :
      (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R)
        (s.piecewise (fun i j => t * (x i + theta) ^ j.val) (fun i j => x i ^ j.val)) =
      t ^ s.card * (Matrix.vandermonde
        (fun i => x i + if i ∈ s then theta else 0)).det := by
    let m : Fin n → Fin n → R := fun i j =>
      (x i + if i ∈ s then theta else 0) ^ j.val
    have hm : s.piecewise (fun i j => t * (x i + theta) ^ j.val) (fun i j => x i ^ j.val) =
        s.piecewise (fun i => t • m i) m := by
      funext i j
      by_cases hi : i ∈ s <;> simp [m, hi]
    rw [hm]
    change (Matrix.detRowAlternating.toMultilinearMap
      (s.piecewise (fun i => t • m i) m)) = _
    rw [MultilinearMap.map_piecewise_smul]
    simp only [Finset.prod_const, smul_eq_mul]
    rfl
  simp_rw [hterm] at hmulti
  rw [← hmulti]
  change (Matrix.of (fun i j : Fin n =>
    t * (x i + theta) ^ j.val + x i ^ j.val)).det = _
  convert hdet using 2
  ext i j
  simp [p, add_comm]

/-- Extracting each coefficient gives the exact binomial mass of every subset size.
There is no separation hypothesis: this is a polynomial identity at all nodes. -/
theorem sum_shifted_vandermonde_card {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (theta : R) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (Matrix.vandermonde (fun i => x i + if i ∈ s then theta else 0)).det) =
      (n.choose r : R) * (Matrix.vandermonde x).det := by
  have hC (v : Fin n → R) :
      (Matrix.vandermonde (fun i => C (v i) : Fin n → R[X])).det =
        C (Matrix.vandermonde v).det := by
    simp only [Matrix.det_vandermonde, map_prod, map_sub]
  have hn (s : Finset (Fin n)) (i : Fin n) :
      C (x i) + (if i ∈ s then C theta else 0 : R[X]) =
        C (x i + if i ∈ s then theta else 0) := by
    by_cases hi : i ∈ s <;> simp [hi]
  have h := sum_shifted_vandermonde (fun i => C (x i)) (C theta) (X : R[X])
  simp_rw [hn, hC] at h
  have hc := congrArg (fun p : R[X] => p.coeff r) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, Polynomial.coeff_one_add_X_pow, ite_mul, zero_mul, one_mul] at hc
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  simpa only [eq_comm] using hc

/-- At distinct nodes the determinant ratios have the same binomial total mass. -/
theorem sum_shifted_vandermonde_ratio {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → F) (hx : Function.Injective x) (theta : F) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (Matrix.vandermonde (fun i => x i + if i ∈ s then theta else 0)).det /
        (Matrix.vandermonde x).det) = (n.choose r : F) := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_shifted_vandermonde_card, mul_assoc,
    mul_inv_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hx), mul_one]

end CBetaE

end
