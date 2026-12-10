/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopRaiseProducts

/-! # Extracting the changed lower row, column and diagonal -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_lowerRaise_row {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin n) (b : Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i = k then (if k < j then b j else 1) else 1) =
      ∏ j : Fin n, if k < j then b j else 1 := by
  have h (i : Fin n) : (∏ j : Fin n, if i = k then (if k < j then b j else 1) else 1) =
      if i = k then (∏ j : Fin n, if k < j then b j else 1) else 1 := by
    by_cases hi : i = k <;> simp only [hi, ite_true, ite_false, Finset.prod_const_one]
  simp_rw [h]
  exact Fintype.prod_ite_eq' k _

theorem prod_lowerRaise_column {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin n) (c : Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if j = k then (if i < k then c i else 1) else 1) =
      ∏ i : Fin n, if i < k then c i else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  exact Fintype.prod_ite_eq' k _

theorem prod_lowerRaise_diagonal {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin n) (d : M) :
    (∏ i : Fin n, ∏ j : Fin n, if i = k then (if j = k then d else 1) else 1) = d := by
  have h (i : Fin n) : (∏ j : Fin n, if i = k then (if j = k then d else 1) else 1) =
      if i = k then d else 1 := by
    by_cases hi : i = k
    · simp only [hi, ite_true]
      exact Fintype.prod_ite_eq' k _
    · simp only [hi, ite_false, Finset.prod_const_one]
  simp_rw [h]
  exact Fintype.prod_ite_eq' k _

theorem prod_lowerRaise_combined {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin n) (b c : Fin n → M) (d : M) :
    d * (∏ j : Fin n, if k < j then b j else 1) *
      (∏ j : Fin n, if j < k then c j else 1) =
      ∏ j : Fin n, if j < k then c j else if k < j then b j else d := by
  conv_lhs => lhs; lhs; rw [← Fintype.prod_ite_eq' k (fun _ => d)]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [hj, not_lt_of_ge hj.le, ne_of_lt hj, ite_false, ite_true, one_mul, mul_one]
  · simp only [lt_self_iff_false, ite_false, ite_true, mul_one]
  · simp only [hj, not_lt_of_ge hj.le, ne_of_gt hj, ite_false, ite_true, one_mul, mul_one]

/-- Partition all top nodes around a chosen lower-row index. -/
theorem prod_lowerRaise_top_partition {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin n) (f : Fin (n + 1) → M) :
    (∏ j : Fin n, if j = k then f k.castSucc * f k.succ
      else if j < k then f j.castSucc else f j.succ) = ∏ i : Fin (n + 1), f i := by
  have hfull : (∏ i : Fin (n + 1), f i) =
      f k.castSucc * ∏ j : Fin n, if k ≤ j then f j.succ else f j.castSucc := by
    rw [Fin.prod_univ_succAbove f k.castSucc]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : k ≤ j
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hj), ite_eq_left hj]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr (lt_of_not_ge hj)),
        ite_eq_right hj]
  rw [hfull]
  conv_rhs => lhs; rw [← Fintype.prod_ite_eq' k (fun _ => f k.castSucc)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [hj, ne_of_lt hj, not_le_of_gt hj, ite_true, ite_false, one_mul]
  · simp only [ite_true, le_refl]
  · simp only [hj.ne', not_lt_of_ge hj.le, hj.le, ite_true, ite_false, one_mul]

end CBetaE

end
