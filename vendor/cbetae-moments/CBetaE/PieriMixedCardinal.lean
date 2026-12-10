/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriMixedCauchy

/-! # The mixed cardinal-basis determinant transformation

At poles separated from both evaluation tuples, the weighted monomial
evaluation matrix changes to the mixed Cauchy-Vandermonde matrix. This is
the common determinant underlying the higher subset kernel identity.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

theorem mixed_cardinal_determinant {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (y : Fin n → F) (theta t : F)
    (hxy : ∀ i j, x i ≠ y j) (hxytheta : ∀ i j, x i ≠ y j + theta) :
    let w := fun j => y j + theta
    let a := fun i => t * (nodeProductPolynomial w).eval (x i) /
      (nodeProductPolynomial w).eval (x i + theta)
    (weightedShiftMatrix x theta a).det *
        ((-1 : F) ^ n * vandermondePairSign F n * (Matrix.vandermonde w).det) =
      (∏ i, (nodeProductPolynomial w).eval (x i)) *
        (mixedCauchyVandermonde x w y t).det * (1 + t) := by
  dsimp only
  let w : Fin n → F := fun j => y j + theta
  let q : F[X] := nodeProductPolynomial w
  let a : Fin (n + 1) → F := fun i => t * q.eval (x i) / q.eval (x i + theta)
  let d : Fin (n + 1) → F := Fin.cons (1 + t) (fun _ => 1)
  have hshift (i : Fin (n + 1)) (j : Fin n) : x i + theta ≠ w j := by
    exact fun h => hxy i j (add_right_cancel h)
  have hq (i : Fin (n + 1)) : q.eval (x i + theta) ≠ 0 :=
    nodeProductPolynomial_eval_ne_zero w (x i + theta) (hshift i)
  have hm : Matrix.of (fun i j : Fin (n + 1) =>
      (completeCardinalFamily w j).eval (x i) + a i * (completeCardinalFamily w j).eval (x i + theta)) =
      Matrix.diagonal (fun i => q.eval (x i)) * mixedCauchyVandermonde x w y t *
        Matrix.diagonal d := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun j => ?_) j
    · change q.eval (x i) + a i * q.eval (x i + theta) = q.eval (x i) * 1 * (1 + t)
      dsimp only [a]
      field_simp [hq i]
    · change (cardinalProductPolynomial w j).eval (x i) +
          a i * (cardinalProductPolynomial w j).eval (x i + theta) =
        q.eval (x i) * (1 / (x i - w j) + t * (1 / (x i - y j))) * 1
      rw [cardinalProductPolynomial_eval_eq_div w (x i) j (hxytheta i j),
        cardinalProductPolynomial_eval_eq_div w (x i + theta) j (hshift i j)]
      have hs : x i + theta - w j = x i - y j := by dsimp only [w]; ring
      have hqi : (nodeProductPolynomial w).eval (x i + theta) ≠ 0 := hq i
      have hwi : x i - w j ≠ 0 := sub_ne_zero.mpr (hxytheta i j)
      dsimp only [a, q]
      rw [hs]
      field_simp [hqi, hwi, sub_ne_zero.mpr (hxy i j)]
  have hd := congrArg Matrix.det hm
  rw [mixed_eval_matrix_eq_weightedShiftMatrix_mul_coeff x theta a
      (completeCardinalFamily w) (completeCardinalFamily_natDegree_lt w),
    Matrix.det_mul, det_completeCardinalFamily_coeff,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hd
  simpa only [d, Fin.prod_cons, Finset.prod_const_one, mul_one] using hd

theorem det_weightedShiftMatrix_ratio_eq_mixedCauchy_ratio
    {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (y : Fin n → F) (theta t : F)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hxytheta : ∀ i j, x i ≠ y j + theta) :
    let w := fun j => y j + theta
    let a := fun i => t * (nodeProductPolynomial w).eval (x i) /
      (nodeProductPolynomial w).eval (x i + theta)
    (weightedShiftMatrix x theta a).det / (Matrix.vandermonde x).det =
      (1 + t) * ((mixedCauchyVandermonde x w y t).det / (cauchyVandermonde x w).det) := by
  let w : Fin n → F := fun j => y j + theta
  let b : F := ∏ i, (nodeProductPolynomial w).eval (x i)
  let c : F := (-1 : F) ^ n * vandermondePairSign F n * (Matrix.vandermonde w).det
  let a : Fin (n + 1) → F := fun i => t * (nodeProductPolynomial w).eval (x i) /
    (nodeProductPolynomial w).eval (x i + theta)
  have hw : Function.Injective w := fun i j h => hy (add_right_cancel h)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => nodeProductPolynomial_eval_ne_zero w (x i) (hxytheta i))
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      · unfold vandermondePairSign
        exact Finset.prod_ne_zero_iff.mpr (fun _ _ =>
          Finset.prod_ne_zero_iff.mpr (fun _ _ => neg_ne_zero.mpr one_ne_zero))
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr hw
  have hdx := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hcv : (cauchyVandermonde x w).det = (Matrix.vandermonde x).det * c / b := by
    rw [det_cauchyVandermonde x w hxytheta]
    dsimp only [b, c, nodeProductPolynomial]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    ring
  have hcvne : (cauchyVandermonde x w).det ≠ 0 := by
    rw [hcv]
    exact div_ne_zero (mul_ne_zero hdx hc) hb
  have hmc := mixed_cardinal_determinant x y theta t hxy hxytheta
  change (weightedShiftMatrix x theta a).det * c =
    b * (mixedCauchyVandermonde x w y t).det * (1 + t) at hmc
  change (weightedShiftMatrix x theta a).det / (Matrix.vandermonde x).det = _
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hdx hcvne).mpr
  rw [hcv, ← mul_div_assoc]
  apply (div_eq_iff hb).mpr
  calc
    _ = (Matrix.vandermonde x).det * ((weightedShiftMatrix x theta a).det * c) := by ring
    _ = _ := by rw [hmc]; ring

end CBetaE

end
