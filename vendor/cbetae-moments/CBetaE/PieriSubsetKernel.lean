/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriCauchyRatios

/-! # The higher coupled subset kernel on separated nodes

The two subset generating sums are equal up to the factor 1+t when the
node ranks differ by one. This is an identity of literal rational products,
proved by two expansions of the same determinant. Extra cross-node
separation remains a hypothesis here; no source Pieri rule is assumed.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem pieri_subset_kernel_generating_generic {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (y : Fin n → F) (theta t : F)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hxytheta : ∀ i j, x i ≠ y j + theta) :
    (∑ s : Finset (Fin (n + 1)), t ^ s.card * nodeSubsetWeight theta x s *
      ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j)) =
    (1 + t) * ∑ s : Finset (Fin n), t ^ s.card * nodeSubsetWeight (-theta) y s *
      ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
  let w : Fin n → F := fun j => y j + theta
  let a : Fin (n + 1) → F := fun i => t * (nodeProductPolynomial w).eval (x i) /
    (nodeProductPolynomial w).eval (x i + theta)
  have ha (i : Fin (n + 1)) : a i = t * ∏ j, (x i - y j - theta) / (x i - y j) := by
    dsimp only [a, w]
    rw [mul_div_assoc, nodeProductPolynomial_shift_ratio]
  have hrow :
      (∑ s : Finset (Fin (n + 1)), t ^ s.card * nodeSubsetWeight theta x s *
        ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j)) =
      (weightedShiftMatrix x theta a).det / (Matrix.vandermonde x).det := by
    rw [det_weightedShiftMatrix_div_vandermonde x hx]
    apply Finset.sum_congr rfl
    intro s _
    simp_rw [ha, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  have hcol : (mixedCauchyVandermonde x w y t).det / (cauchyVandermonde x w).det =
      ∑ s : Finset (Fin n), t ^ s.card * nodeSubsetWeight (-theta) y s *
        ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
    rw [det_mixedCauchyVandermonde, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc, ← div_eq_mul_inv,
      cauchyVandermonde_piecewise_ratio x y theta s hx hy hxy hxytheta]
    ring
  rw [hrow]
  have hr := det_weightedShiftMatrix_ratio_eq_mixedCauchy_ratio x y theta t hx hy hxy hxytheta
  change (weightedShiftMatrix x theta a).det / (Matrix.vandermonde x).det =
    (1 + t) * ((mixedCauchyVandermonde x w y t).det / (cauchyVandermonde x w).det) at hr
  rw [hr, hcol]

end CBetaE

end
