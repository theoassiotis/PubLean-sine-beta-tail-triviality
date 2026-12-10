/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriMixedCardinal

/-! # Explicit subset products for shifted Cauchy-Vandermonde ratios -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem det_vandermonde_translate {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (c : R) :
    (Matrix.vandermonde (fun i => x i + c)).det = (Matrix.vandermonde x).det := by
  simp only [Matrix.det_vandermonde, add_sub_add_right_eq_sub]

noncomputable def crossNodeProduct {F : Type*} [CommRing F] {m n : ℕ}
    (x : Fin m → F) (y : Fin n → F) : F := ∏ i, ∏ j, (x i - y j)

theorem crossNodeProduct_ne_zero {F : Type*} [Field F] {m n : ℕ}
    (x : Fin m → F) (y : Fin n → F) (hxy : ∀ i j, x i ≠ y j) :
    crossNodeProduct x y ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hxy i j)))

theorem crossNodeProduct_piecewise_ratio {F : Type*} [Field F] {m n : ℕ}
    (x : Fin m → F) (y : Fin n → F) (theta : F) (s : Finset (Fin n))
    (hxytheta : ∀ i j, x i ≠ y j + theta) :
    crossNodeProduct x (fun j => y j + theta) /
        crossNodeProduct x (s.piecewise y (fun j => y j + theta)) =
      ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
  have hprod (j : Fin n) :
      (∏ i, (x i - (y j + theta)) / (x i - s.piecewise y (fun j => y j + theta) j)) =
      if j ∈ s then ∏ i, (x i - y j - theta) / (x i - y j) else 1 := by
    by_cases hj : j ∈ s
    · simp only [Finset.piecewise, hj, ite_true]
      apply Finset.prod_congr rfl
      intro i _
      rw [show x i - (y j + theta) = x i - y j - theta by ring]
    · simp only [Finset.piecewise, hj, ite_false]
      simp only [div_self (sub_ne_zero.mpr (hxytheta _ j)), Finset.prod_const_one]
  unfold crossNodeProduct
  rw [Finset.prod_comm (f := fun i j => x i - (y j + theta)),
    Finset.prod_comm (f := fun i j => x i - s.piecewise y (fun j => y j + theta) j),
    ← Finset.prod_div_distrib]
  simp_rw [← Finset.prod_div_distrib, hprod]
  rw [← Finset.prod_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem shifted_pole_vandermonde_ratio {F : Type*} [Field F] {n : ℕ}
    (y : Fin n → F) (hy : Function.Injective y) (theta : F) (s : Finset (Fin n)) :
    (Matrix.vandermonde (s.piecewise y (fun j => y j + theta))).det /
        (Matrix.vandermonde (fun j => y j + theta)).det = nodeSubsetWeight (-theta) y s := by
  have hv : s.piecewise y (fun j => y j + theta) =
      fun j => (y j + if j ∈ s then -theta else 0) + theta := by
    funext j
    by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
  rw [hv, det_vandermonde_translate, det_vandermonde_translate,
    nodeSubsetWeight_eq_vandermonde_ratio (-theta) y hy s]

theorem cauchyVandermonde_piecewise_ratio {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (y : Fin n → F) (theta : F) (s : Finset (Fin n))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hxytheta : ∀ i j, x i ≠ y j + theta) :
    (cauchyVandermonde x (s.piecewise y (fun j => y j + theta))).det /
        (cauchyVandermonde x (fun j => y j + theta)).det =
      nodeSubsetWeight (-theta) y s *
        ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
  let w : Fin n → F := fun j => y j + theta
  let v : Fin n → F := s.piecewise y w
  have hcross : ∀ i j, x i ≠ v j := by
    intro i j
    by_cases hj : j ∈ s
    · simpa only [v, Finset.piecewise, hj, ite_true] using hxy i j
    · simpa only [v, Finset.piecewise, hj, ite_false] using hxytheta i j
  have hw : Function.Injective w := fun i j h => hy (add_right_cancel h)
  have hdx := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hdw := Matrix.det_vandermonde_ne_zero_iff.mpr hw
  have hDw := crossNodeProduct_ne_zero x w hxytheta
  have hDv := crossNodeProduct_ne_zero x v hcross
  have hsign : vandermondePairSign F n ≠ 0 := by
    unfold vandermondePairSign
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ =>
      Finset.prod_ne_zero_iff.mpr (fun _ _ => neg_ne_zero.mpr one_ne_zero))
  have hneg : (-1 : F) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← shifted_pole_vandermonde_ratio y hy theta s,
    ← crossNodeProduct_piecewise_ratio x y theta s hxytheta]
  change (cauchyVandermonde x v).det / (cauchyVandermonde x w).det =
    (Matrix.vandermonde v).det / (Matrix.vandermonde w).det *
      (crossNodeProduct x w / crossNodeProduct x v)
  rw [det_cauchyVandermonde x v hcross, det_cauchyVandermonde x w hxytheta]
  change (((-1 : F) ^ n * vandermondePairSign F n) * (Matrix.vandermonde x).det *
      (Matrix.vandermonde v).det / crossNodeProduct x v) /
    (((-1 : F) ^ n * vandermondePairSign F n) * (Matrix.vandermonde x).det *
      (Matrix.vandermonde w).det / crossNodeProduct x w) = _
  field_simp [hneg, hsign, hdx, hdw, hDw, hDv]

theorem nodeProductPolynomial_shift_ratio {F : Type*} [Field F] {n : ℕ}
    (y : Fin n → F) (theta z : F) :
    (nodeProductPolynomial (fun j => y j + theta)).eval z /
        (nodeProductPolynomial (fun j => y j + theta)).eval (z + theta) =
      ∏ j, (z - y j - theta) / (z - y j) := by
  simp only [nodeProductPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, add_sub_add_right_eq_sub]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [show z - (y j + theta) = z - y j - theta by ring]

end CBetaE

end
