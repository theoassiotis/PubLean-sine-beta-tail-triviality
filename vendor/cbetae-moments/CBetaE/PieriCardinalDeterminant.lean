/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSubsetWeights
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Cardinal-polynomial determinants for the higher Pieri kernel

The coefficient determinant of the unnormalised Lagrange cardinal polynomials
is a signed Vandermonde. The sign is kept as a finite product, avoiding any
unnecessary parity convention in subsequent determinant ratios.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

noncomputable def nodeDerivativeProduct {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) (i : Fin n) : F := ∏ j ∈ Finset.univ.erase i, (x i - x j)

def vandermondePairSign (F : Type*) [CommRing F] (n : ℕ) : F :=
  ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : F)

theorem prod_nodeDerivativeProduct {F : Type*} [CommRing F] {n : ℕ} (x : Fin n → F) :
    (∏ i, nodeDerivativeProduct x i) =
      vandermondePairSign F n * (Matrix.vandermonde x).det ^ 2 := by
  have he (i : Fin n) : Finset.univ.erase i = ({i}ᶜ : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl, Finset.mem_singleton]
  unfold nodeDerivativeProduct
  simp_rw [he]
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j : Fin n => x j - x i)]
  calc
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : F) * (x j - x i) ^ 2 := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow, Matrix.det_vandermonde, vandermondePairSign]

/-- Evaluating arbitrary polynomials of degree less than the matrix size. -/
theorem eval_matrix_eq_vandermonde_mul_coeff {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) (p : Fin n → F[X]) (hp : ∀ j, (p j).natDegree < n) :
    Matrix.of (fun i j : Fin n => (p j).eval (x i)) =
      Matrix.vandermonde x * Matrix.of (fun i j : Fin n => (p j).coeff i.val) := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, Polynomial.eval_eq_sum_range' (hp j), ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.vandermonde_apply, Matrix.of_apply]
  exact mul_comm _ _

noncomputable def cardinalProductPolynomial {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) (j : Fin n) : F[X] :=
  ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l))

theorem cardinalProductPolynomial_eval {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) (i j : Fin n) :
    (cardinalProductPolynomial x j).eval (x i) = if i = j then nodeDerivativeProduct x i else 0 := by
  simp only [cardinalProductPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rfl
  · rw [ite_eq_right hij]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)

theorem cardinalProductPolynomial_natDegree_lt {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → F) (j : Fin n) : (cardinalProductPolynomial x j).natDegree < n := by
  rw [cardinalProductPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hj := j.isLt
  omega

/-- The complete coefficient determinant of the cardinal polynomial family. -/
theorem det_cardinalProductPolynomial_coeff_of_injective {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → F) (hx : Function.Injective x) :
    (Matrix.of (fun i j : Fin n => (cardinalProductPolynomial x j).coeff i.val)).det =
      vandermondePairSign F n * (Matrix.vandermonde x).det := by
  have hm := eval_matrix_eq_vandermonde_mul_coeff x (cardinalProductPolynomial x)
    (cardinalProductPolynomial_natDegree_lt x)
  have hdiag : Matrix.of (fun i j : Fin n => (cardinalProductPolynomial x j).eval (x i)) =
      Matrix.diagonal (nodeDerivativeProduct x) := by
    ext i j
    rw [Matrix.of_apply]
    rw [cardinalProductPolynomial_eval]
    rfl
  rw [hdiag] at hm
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_diagonal, Matrix.det_mul, prod_nodeDerivativeProduct] at hd
  apply mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  calc
    _ = vandermondePairSign F n * (Matrix.vandermonde x).det ^ 2 := hd.symm
    _ = _ := by ring

theorem cardinalProductPolynomial_eq_of_node_eq {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) {i j : Fin n} (hne : i ≠ j) (heq : x i = x j) :
    cardinalProductPolynomial x i = cardinalProductPolynomial x j := by
  let f : Fin n → F[X] := fun l => Polynomial.X - Polynomial.C (x l)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  calc
    _ = f j * ∏ l ∈ (Finset.univ.erase i).erase j, f l :=
      (Finset.mul_prod_erase _ f hj).symm
    _ = f i * ∏ l ∈ (Finset.univ.erase j).erase i, f l := by
      rw [Finset.erase_right_comm]
      simp only [f, heq]
    _ = _ := Finset.mul_prod_erase _ f hi

/-- The coefficient formula includes coincident nodes: both determinants vanish. -/
theorem det_cardinalProductPolynomial_coeff {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → F) :
    (Matrix.of (fun i j : Fin n => (cardinalProductPolynomial x j).coeff i.val)).det =
      vandermondePairSign F n * (Matrix.vandermonde x).det := by
  by_cases hx : Function.Injective x
  · exact det_cardinalProductPolynomial_coeff_of_injective x hx
  · simp only [Function.Injective] at hx
    push Not at hx
    obtain ⟨i, j, heq, hne⟩ := hx
    have hp := cardinalProductPolynomial_eq_of_node_eq x hne heq
    have hd : (Matrix.of (fun a b : Fin n => (cardinalProductPolynomial x b).coeff a.val)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => congrArg (fun p : F[X] => p.coeff k.val) hp)
    rw [hd, Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i, j, heq, hne⟩, mul_zero]

end CBetaE

end
