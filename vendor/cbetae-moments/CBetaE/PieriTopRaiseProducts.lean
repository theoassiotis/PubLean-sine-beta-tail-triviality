/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Signatures
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Selecting the row and column changed by a top increment -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_topRaise_row {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin (n + 1)) (a : Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
      (if i.castSucc = k then a j else 1) else 1) =
      ∏ j : Fin n, if k ≤ j.castSucc then a j else 1 := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  calc
    _ = ∏ i : Fin (n + 1), if i = k then (if i ≤ j.castSucc then a j else 1) else 1 := by
      rw [Fin.prod_univ_castSucc]
      have hlast : ¬ Fin.last n ≤ j.castSucc := not_le_of_gt (Fin.castSucc_lt_last j)
      simp only [hlast, ite_false, ite_self, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      by_cases he : i.castSucc = k
      · subst k
        simp only [ite_true, Fin.castSucc_le_castSucc_iff]
      · simp only [he, ite_false, ite_self]
    _ = _ := Fintype.prod_ite_eq' k _

theorem prod_topRaise_column {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin (n + 1)) (d : Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
      (if j.succ = k then d i else 1) else 1) =
      ∏ i : Fin n, if i.succ ≤ k then d i else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ j : Fin (n + 1), if j = k then (if i.succ ≤ j then d i else 1) else 1 := by
      rw [Fin.prod_univ_succ]
      have hzero : ¬ i.succ ≤ (0 : Fin (n + 1)) := not_le_of_gt (Fin.succ_pos i)
      simp only [hzero, ite_false, ite_self, one_mul]
      apply Finset.prod_congr rfl
      intro j _
      by_cases he : j.succ = k
      · subst k
        simp only [ite_true, Fin.succ_le_succ_iff]
      · simp only [he, ite_false, ite_self]
    _ = _ := Fintype.prod_ite_eq' k _

/-- The two affected sets partition the lower-row indices, including at both ends. -/
theorem prod_topRaise_row_column {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin (n + 1)) (a d : Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
      (if i.castSucc = k then a j else 1) * (if j.succ = k then d i else 1) else 1) =
      ∏ j : Fin n, if k ≤ j.castSucc then a j else d j := by
  have hsplit (i j : Fin n) :
      (if i ≤ j then (if i.castSucc = k then a j else 1) *
        (if j.succ = k then d i else 1) else 1) =
      (if i ≤ j then (if i.castSucc = k then a j else 1) else 1) *
        (if i ≤ j then (if j.succ = k then d i else 1) else 1) := by
    split_ifs <;> simp
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [prod_topRaise_row, prod_topRaise_column, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : k ≤ j.castSucc
  · have hn : ¬ j.succ ≤ k := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hj ⊢
      omega
    simp only [hj, hn, ite_true, ite_false, mul_one]
  · have hn : j.succ ≤ k := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hj ⊢
      omega
    simp only [hj, hn, ite_true, ite_false, one_mul]

/-- Deleting a top index is the piecewise cast/successor parametrisation. -/
theorem prod_topRaise_complement {M : Type*} [CommMonoid M] {n : ℕ}
    (k : Fin (n + 1)) (f : Fin (n + 1) → M) :
    (∏ j : Fin n, if k ≤ j.castSucc then f j.succ else f j.castSucc) =
      ∏ j ∈ Finset.univ.erase k, f j := by
  calc
    _ = ∏ j : Fin n, f (k.succAbove j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : k ≤ j.castSucc
      · rw [ite_eq_left hj, Fin.succAbove_of_le_castSucc _ _ hj]
      · rw [ite_eq_right hj, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hj)]
    _ = _ := by
      apply Finset.prod_bij (fun j _ => k.succAbove j)
      · intro j _
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
      · intro a _ b _ hab
        exact Fin.succAbove_right_injective hab
      · intro j hj
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
        exact ⟨i, Finset.mem_univ _, hi⟩
      · intro j _
        rfl

end CBetaE

end
