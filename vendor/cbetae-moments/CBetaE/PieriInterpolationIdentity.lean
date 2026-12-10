/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # A general rational interpolation identity for the Pieri argument

This is an all-rank finite algebraic identity, proved by interpolation of the
difference of two monic products. It does not assume Jack symmetry or Pieri.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

/-- The sum of the residues of two equally-sized monic products, written
without rational functions. Node-dependent shifts are permitted. -/
theorem sum_shifted_node_products {F I : Type*} [Field F] [DecidableEq I] (s : Finset I)
    (x c : I → F) (hx : Set.InjOn x s) :
    (∑ i ∈ s, c i * ∏ j ∈ s.erase i, (x i - x j + c j) / (x i - x j)) = ∑ i ∈ s, c i := by
  by_cases hs : s.Nonempty
  · let P : F[X] := ∏ i ∈ s, (X - C (x i))
    let Q : F[X] := ∏ i ∈ s, (X - C (x i - c i))
    have hP : P.Monic := Polynomial.monic_prod_X_sub_C x s
    have hQ : Q.Monic := Polynomial.monic_prod_X_sub_C (fun i => x i - c i) s
    have hdP : P.degree = s.card := by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero]
      simp only [P, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    have hdQ : Q.degree = s.card := by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
      simp only [Q, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    have hdeg : (Q - P).degree < s.card := by
      rw [← hdQ]
      exact Polynomial.degree_sub_lt_left (hdQ.trans hdP.symm) hQ.ne_zero
        (hQ.leadingCoeff.trans hP.leadingCoeff.symm)
    have hcoeff : (Q - P).coeff (s.card - 1) = ∑ i ∈ s, c i := by
      rw [Polynomial.coeff_sub]
      change (∏ i ∈ s, (X - C (x i - c i)) : F[X]).coeff (s.card - 1) -
        (∏ i ∈ s, (X - C (x i)) : F[X]).coeff (s.card - 1) = _
      rw [Polynomial.prod_X_sub_C_coeff_card_pred s _ hs.card_pos,
        Polynomial.prod_X_sub_C_coeff_card_pred s _ hs.card_pos, Finset.sum_sub_distrib]
      ring
    have heval (i : I) (hi : i ∈ s) :
        (Q - P).eval (x i) = c i * ∏ j ∈ s.erase i, (x i - x j + c j) := by
      have hp : P.eval (x i) = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        apply Finset.prod_eq_zero hi
        exact sub_self _
      rw [Polynomial.eval_sub, hp, sub_zero]
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have he (j : I) : x i - (x j - c j) = x i - x j + c j := by ring
      simp_rw [he]
      rw [← Finset.mul_prod_erase s (fun j => x i - x j + c j) hi]
      simp only [sub_self, zero_add]
    have h := Lagrange.coeff_eq_sum hx hdeg
    rw [hcoeff] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heval i hi, Finset.prod_div_distrib, mul_div_assoc]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [he]
    simp only [Finset.sum_empty]

/-- The uniform-shift one-row rational identity, for arbitrary finite rank. -/
theorem sum_uniform_shifted_products {F I : Type*} [Field F] [DecidableEq I] (s : Finset I)
    (x : I → F) (hx : Set.InjOn x s) (theta : F) (ht : theta ≠ 0) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, (x i - x j + theta) / (x i - x j)) = (s.card : F) := by
  have h := sum_shifted_node_products s x (fun _ => theta) hx
  rw [← Finset.mul_sum] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  apply (mul_left_cancel₀ ht)
  simpa only [mul_comm] using h

end CBetaE

end
