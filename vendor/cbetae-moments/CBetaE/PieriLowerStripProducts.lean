/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerStripFactors
public import CBetaE.PieriLowerRaiseProducts

/-! # Product assembly for simultaneous lower-strip increments -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_le_eq_prod_lt {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) (hdiag : ∀ i, f i i = 1) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then f i j else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then f i j else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, h.le, ite_true]
  · simp only [le_refl, lt_self_iff_false, ite_true, ite_false, hdiag]
  · simp only [not_le_of_gt h, not_lt_of_ge h.le, ite_false]

theorem nodeSubsetWeight_eq_lower_triangle {n : ℕ} (theta : ℝ)
    (y : Fin n → ℝ) (s : Finset (Fin n)) :
    nodeSubsetWeight theta y s = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then stripPairKernel theta y s i j else 1 := by
  rw [prod_le_eq_prod_lt _ (by intro i; by_cases hi : i ∈ s <;> simp [stripPairKernel, hi])]
  cases n with
  | zero => simp [nodeSubsetWeight]
  | succ n => rw [nodeSubsetWeight_eq_strip_triangle, ← prod_top_strict_pairs]

theorem stripHookProduct_eq_lower_triangle {n : ℕ} (delta : ℝ)
    (mu : Signature n) (s : Finset (Fin n)) :
    stripHookProduct delta mu s = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then stripPairHook delta (signatureSpectralNode delta mu) s i j else 1 := by
  rw [prod_le_eq_prod_lt _ (by intro i; by_cases hi : i ∈ s <;> simp [stripPairHook, hi])]
  unfold stripHookProduct stripPairHook
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j <;> simp only [hij, true_and, false_and, ite_true, ite_false]

theorem prod_lower_strip_cross_indices {M : Type*} [CommMonoid M] {n : ℕ}
    (s : Finset (Fin n)) (f : Fin n → Fin (n + 1) → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
      (if i ∈ s then f i j.succ else 1) * (if j ∈ s then f j i.castSucc else 1) else 1) =
      ∏ k ∈ s, ∏ a : Fin (n + 1), f k a := by
  have hsplit (i j : Fin n) :
      (if i ≤ j then (if i ∈ s then f i j.succ else 1) *
        (if j ∈ s then f j i.castSucc else 1) else 1) =
      (if i ∈ s then (if i ≤ j then f i j.succ else 1) else 1) *
        (if j ∈ s then (if i ≤ j then f j i.castSucc else 1) else 1) := by
    by_cases hij : i ≤ j <;> by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hij, hi, hj]
  have hrow (i : Fin n) :
      (∏ j : Fin n, if i ∈ s then (if i ≤ j then f i j.succ else 1) else 1) =
      if i ∈ s then ∏ j : Fin n, if i ≤ j then f i j.succ else 1 else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  have hcol (j : Fin n) :
      (∏ i : Fin n, if j ∈ s then (if i ≤ j then f j i.castSucc else 1) else 1) =
      if j ∈ s then ∏ i : Fin n, if i ≤ j then f j i.castSucc else 1 else 1 := by
    by_cases hj : j ∈ s <;> simp [hj]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  conv_lhs => rhs; rw [Finset.prod_comm]
  simp_rw [hrow, hcol]
  rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [← Finset.prod_mul_distrib, ← prod_lowerRaise_top_partition k (f k)]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy j k with h | rfl | h
  · simp only [not_le_of_gt h, h.le, h, ne_of_lt h, ite_false, ite_true, one_mul]
  · simp only [le_refl, ite_true, mul_comm]
  · simp only [h.le, not_le_of_gt h, not_lt_of_ge h.le, ne_of_gt h, ite_true, ite_false, mul_one]

end CBetaE

end
