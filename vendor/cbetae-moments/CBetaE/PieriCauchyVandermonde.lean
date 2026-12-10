/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriCardinalDeterminant

/-! # The Cauchy-Vandermonde determinant for the higher subset kernel

The determinant has one constant column and the simple-pole columns. The
formula is proved from actual polynomial evaluation matrices and includes
coincident pole nodes, provided no evaluation node is a pole.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

noncomputable def nodeProductPolynomial {F : Type*} [CommRing F] {n : ℕ}
    (w : Fin n → F) : F[X] := ∏ j : Fin n, (Polynomial.X - Polynomial.C (w j))

noncomputable def completeCardinalFamily {F : Type*} [CommRing F] {n : ℕ}
    (w : Fin n → F) : Fin (n + 1) → F[X] :=
  Fin.cons (nodeProductPolynomial w) (cardinalProductPolynomial w)

theorem completeCardinalFamily_natDegree_lt {F : Type*} [Field F] {n : ℕ}
    (w : Fin n → F) (j : Fin (n + 1)) : (completeCardinalFamily w j).natDegree < n + 1 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [completeCardinalFamily, Fin.cons_zero, nodeProductPolynomial,
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self n
  · exact (cardinalProductPolynomial_natDegree_lt w j).trans (Nat.lt_succ_self n)

theorem det_completeCardinalFamily_coeff {F : Type*} [Field F] {n : ℕ}
    (w : Fin n → F) :
    (Matrix.of (fun i j : Fin (n + 1) => (completeCardinalFamily w j).coeff i.val)).det =
      (-1 : F) ^ n * vandermondePairSign F n * (Matrix.vandermonde w).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of (fun i j => (completeCardinalFamily w j).coeff i.val)
  have hdeg : (nodeProductPolynomial w).natDegree = n := by
    simp only [nodeProductPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  have hmon : (nodeProductPolynomial w).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (w j))
  have hrow (j : Fin (n + 1)) : A (Fin.last n) j = if j = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change (nodeProductPolynomial w).coeff n = _
      simpa only [hdeg, ite_true] using hmon.coeff_natDegree
    · change (cardinalProductPolynomial w j).coeff n = _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (cardinalProductPolynomial_natDegree_lt w j)]
      exact (ite_eq_right (Fin.succ_ne_zero j)).symm
  have hminor : A.submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove =
      Matrix.of (fun i j : Fin n => (cardinalProductPolynomial w j).coeff i.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last_apply, Fin.zero_succAbove,
      A, Matrix.of_apply, completeCardinalFamily, Fin.cons_succ, Fin.val_castSucc]
  change A.det = _
  rw [Matrix.det_succ_row A (Fin.last n), Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [hrow, ite_eq_left rfl, Fin.val_last, Fin.val_zero, Nat.add_zero, mul_one,
      hminor, det_cardinalProductPolynomial_coeff]
    exact (mul_assoc _ _ _).symm
  · intro j _ hj
    rw [hrow, ite_eq_right hj, mul_zero, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

noncomputable def cauchyVandermonde {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (w : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (fun i => Fin.cons 1 (fun j => 1 / (x i - w j)))

theorem nodeProductPolynomial_eval_factor {F : Type*} [CommRing F] {n : ℕ}
    (w : Fin n → F) (z : F) (j : Fin n) :
    (nodeProductPolynomial w).eval z = (z - w j) * (cardinalProductPolynomial w j).eval z := by
  simp only [nodeProductPolynomial, cardinalProductPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem nodeProductPolynomial_eval_ne_zero {F : Type*} [Field F] {n : ℕ}
    (w : Fin n → F) (z : F) (hz : ∀ j, z ≠ w j) :
    (nodeProductPolynomial w).eval z ≠ 0 := by
  simp only [nodeProductPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hz j))

theorem cardinalProductPolynomial_eval_eq_div {F : Type*} [Field F] {n : ℕ}
    (w : Fin n → F) (z : F) (j : Fin n) (hz : z ≠ w j) :
    (cardinalProductPolynomial w j).eval z = (nodeProductPolynomial w).eval z / (z - w j) := by
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  rw [nodeProductPolynomial_eval_factor]
  exact mul_comm _ _

theorem det_cauchyVandermonde {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (w : Fin n → F) (hcross : ∀ i j, x i ≠ w j) :
    (cauchyVandermonde x w).det =
      (((-1 : F) ^ n * vandermondePairSign F n) *
        (Matrix.vandermonde x).det * (Matrix.vandermonde w).det) /
        (∏ i : Fin (n + 1), ∏ j : Fin n, (x i - w j)) := by
  have hmatrix : Matrix.diagonal (fun i => (nodeProductPolynomial w).eval (x i)) *
      cauchyVandermonde x w =
      Matrix.of (fun i j : Fin (n + 1) => (completeCardinalFamily w j).eval (x i)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [cauchyVandermonde, Matrix.of_apply, Fin.cons_zero, completeCardinalFamily, mul_one]
    · simp only [cauchyVandermonde, Matrix.of_apply, Fin.cons_succ, completeCardinalFamily]
      rw [nodeProductPolynomial_eval_factor w (x i) j]
      have hn : x i - w j ≠ 0 := sub_ne_zero.mpr (hcross i j)
      field_simp [hn]
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul, Matrix.det_diagonal,
    eval_matrix_eq_vandermonde_mul_coeff x (completeCardinalFamily w)
      (completeCardinalFamily_natDegree_lt w), Matrix.det_mul, det_completeCardinalFamily_coeff] at hdet
  simp only [nodeProductPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hdet
  have hden : (∏ i : Fin (n + 1), ∏ j : Fin n, (x i - w j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact sub_ne_zero.mpr (hcross i j)
  apply (eq_div_iff hden).mpr
  calc
    _ = (∏ i : Fin (n + 1), ∏ j : Fin n, (x i - w j)) * (cauchyVandermonde x w).det := mul_comm _ _
    _ = _ := hdet
    _ = _ := by ring

end CBetaE

end
