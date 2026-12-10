/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriInterpolationIdentity
import Mathlib.Tactic.LinearCombination

/-! # The arbitrary-rank one-box rational kernel identity

The two node sets may have arbitrary finite cardinalities. This algebraic
identity is separate from the remaining Jack coefficient and boundary proofs.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_univ_erase_eq_ite {I M : Type*} [Fintype I] [DecidableEq I] [CommMonoid M]
    (f : I → M) (i : I) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j, if j ≠ i then f j else 1 := by
  rw [← Finset.prod_ite_mem_eq (Finset.univ.erase i) f]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

theorem prod_erase_sum_inl {I J M : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommMonoid M]
    (f : I ⊕ J → M) (i : I) :
    (∏ j ∈ Finset.univ.erase (Sum.inl i), f j) =
      (∏ j ∈ Finset.univ.erase i, f (Sum.inl j)) * ∏ k : J, f (Sum.inr k) := by
  have hs : (Finset.univ : Finset (I ⊕ J)).erase (Sum.inl i) =
      (Finset.univ.erase i).disjSum (Finset.univ : Finset J) := by
    ext j
    cases j <;> simp
  rw [hs, Finset.prod_disjSum]

theorem prod_erase_sum_inr {I J M : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommMonoid M]
    (f : I ⊕ J → M) (i : J) :
    (∏ j ∈ Finset.univ.erase (Sum.inr i), f j) =
      (∏ j : I, f (Sum.inl j)) * ∏ k ∈ Finset.univ.erase i, f (Sum.inr k) := by
  have hs : (Finset.univ : Finset (I ⊕ J)).erase (Sum.inr i) =
      (Finset.univ : Finset I).disjSum (Finset.univ.erase i) := by
    ext j
    cases j <;> simp
  rw [hs, Finset.prod_disjSum]

/-- The degree-one rational intertwining identity behind the one-box Pieri step.
All poles are excluded by the single injectivity condition on the combined nodes. -/
theorem pieri_rational_kernel_one {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : I → F) (y : J → F) (hxy : Function.Injective (Sum.elim x y))
    (theta : F) (ht : theta ≠ 0) :
    (∑ i : I, (∏ j ∈ Finset.univ.erase i, (x i - x j + theta) / (x i - x j)) *
      ∏ k : J, (x i - y k - theta) / (x i - y k)) -
    (∑ k : J, (∏ l ∈ Finset.univ.erase k, (y k - y l - theta) / (y k - y l)) *
      ∏ i : I, (x i - y k - theta) / (x i - y k)) =
      (Fintype.card I : F) - (Fintype.card J : F) := by
  let z : I ⊕ J → F := Sum.elim x y
  let c : I ⊕ J → F := Sum.elim (fun _ => theta) (fun _ => -theta)
  have h := sum_shifted_node_products Finset.univ z c hxy.injOn
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have hleft (i : I) :
      c (Sum.inl i) * ∏ j ∈ Finset.univ.erase (Sum.inl i),
        (z (Sum.inl i) - z j + c j) / (z (Sum.inl i) - z j) =
      theta * ((∏ j ∈ Finset.univ.erase i, (x i - x j + theta) / (x i - x j)) *
        ∏ k : J, (x i - y k - theta) / (x i - y k)) := by
    rw [prod_erase_sum_inl]
    simp only [z, c, Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg]
  have hneg (a b : F) : (a - b + theta) / (a - b) = (b - a - theta) / (b - a) := by
    rw [show a - b + theta = -(b - a - theta) by ring,
      show a - b = -(b - a) by ring, neg_div_neg_eq]
  have hright (k : J) :
      c (Sum.inr k) * ∏ j ∈ Finset.univ.erase (Sum.inr k),
        (z (Sum.inr k) - z j + c j) / (z (Sum.inr k) - z j) =
      -theta * ((∏ l ∈ Finset.univ.erase k, (y k - y l - theta) / (y k - y l)) *
        ∏ i : I, (x i - y k - theta) / (x i - y k)) := by
    rw [prod_erase_sum_inr]
    dsimp only [z, c, Sum.elim_inl, Sum.elim_inr]
    simp_rw [hneg]
    rw [mul_comm (∏ i : I, (x i - y k - theta) / (x i - y k))]
    simp only [sub_eq_add_neg]
  simp_rw [hleft, hright] at h
  simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  apply mul_left_cancel₀ ht
  linear_combination h

end CBetaE

end
