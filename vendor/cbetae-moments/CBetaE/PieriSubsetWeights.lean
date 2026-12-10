/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriVandermonde
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Ring

/-! # Exact binomial normalisation for all subset raising weights

The node products are identified with shifted Vandermonde ratios. This proves
their total mass for every subset size, without an assumed Pieri formula.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The cross product for a simultaneous uniform shift of a subset of nodes. -/
noncomputable def nodeSubsetWeight {F : Type*} [Field F] {n : ℕ}
    (theta : F) (x : Fin n → F) (s : Finset (Fin n)) : F :=
  ∏ i ∈ s, ∏ j ∈ Finset.univ \ s, (x i - x j + theta) / (x i - x j)

/-- The literal rational cross product is the shifted Vandermonde ratio. -/
theorem nodeSubsetWeight_eq_vandermonde_ratio {F : Type*} [Field F] {n : ℕ}
    (theta : F) (x : Fin n → F) (hx : Function.Injective x) (s : Finset (Fin n)) :
    nodeSubsetWeight theta x s =
      (Matrix.vandermonde (fun i => x i + if i ∈ s then theta else 0)).det /
        (Matrix.vandermonde x).det := by
  let f : Fin n → Fin n → F := fun i j =>
    if i ∈ s ∧ j ∉ s then (x i - x j + theta) / (x i - x j) else 1
  have hpair (i j : Fin n) (hij : i < j) :
      ((x j + if j ∈ s then theta else 0) -
        (x i + if i ∈ s then theta else 0)) / (x j - x i) = f j i * f i j := by
    have hne : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (ne_of_gt hij))
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp only [hi, hj, ite_true, f, not_true_eq_false, and_false, ite_false, mul_one]
      rw [show x j + theta - (x i + theta) = x j - x i by ring, div_self hne]
    · simp only [hi, hj, ite_true, ite_false, add_zero, f, not_false_eq_true,
        true_and, false_and, one_mul]
      rw [show x j - (x i + theta) = -(x i - x j + theta) by ring,
        show x j - x i = -(x i - x j) by ring, neg_div_neg_eq]
    · simp only [hi, hj, ite_true, ite_false, add_zero, f, not_false_eq_true,
        true_and, false_and, mul_one]
      congr 1
      ring
    · simp [hi, hj, f, div_self hne]
  have hdiag (i : Fin n) : f i i = 1 := by simp [f]
  have hfull : (∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), f j i) = ∏ i, ∏ j, f i j := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have he : j = i := by simpa using hj
    subst j
    exact hdiag i
  have hprod (i : Fin n) :
      (∏ j, f i j) = if i ∈ s then
        ∏ j ∈ Finset.univ \ s, (x i - x j + theta) / (x i - x j) else 1 := by
    by_cases hi : i ∈ s
    · simp only [f, hi, true_and, ite_true]
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp
    · simp [f, hi]
  symm
  calc
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((x j + if j ∈ s then theta else 0) -
          (x i + if i ∈ s then theta else 0)) / (x j - x i) := by
      simp only [Matrix.det_vandermonde, Finset.prod_div_distrib]
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i * f i j := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j hj
      exact hpair i j (Finset.mem_Ioi.mp hj)
    _ = ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), f j i :=
      Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag f
    _ = ∏ i, ∏ j, f i j := hfull
    _ = nodeSubsetWeight theta x s := by
      simp_rw [hprod]
      exact Finset.prod_ite_mem_eq s _

/-- The all-rank, all-subset-size rational normalisation identity. -/
theorem sum_nodeSubsetWeight {F : Type*} [Field F] {n : ℕ}
    (theta : F) (x : Fin n → F) (hx : Function.Injective x) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, nodeSubsetWeight theta x s) =
      (n.choose r : F) := by
  simp_rw [nodeSubsetWeight_eq_vandermonde_ratio theta x hx]
  exact sum_shifted_vandermonde_ratio x hx theta r

end CBetaE

end
