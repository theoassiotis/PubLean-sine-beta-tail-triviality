/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Bijection
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Row sums under the fixed-triangle bijection

An upper row consists of a constant block, a free row from the decreasing
side, and a zero block. This identity transports the source sum constraints.
-/

@[expose] public section

namespace CBetaE.PairedPattern

theorem rowSum_restored_lower {N m : ℕ} (a : PairedPattern N m)
    (r : ℕ) (hr : r ≤ m) :
    rowSum (a.toRectangular.row r (by omega)) = rowSum (a.left.row r hr) := by
  apply Finset.sum_congr rfl
  intro i _
  exact a.restoredRow_lower hr i

/-- The fixed entries add precisely `N * (r - m)` to an upper row sum. -/
theorem rowSum_restored_high {N m : ℕ} (a : PairedPattern N m)
    (r : ℕ) (hr : r ≤ 2 * m) (hm : m ≤ r) :
    rowSum (a.toRectangular.row r hr) =
      N * (r - m) + rowSum (a.right.row (2 * m - r) (by omega)) := by
  let d := r - m
  let s := 2 * m - r
  have hdim : r = d + s + d := by dsimp [d, s]; omega
  let f : Fin (d + s + d) → ℕ := fun i => a.restoredRow r hr ⟨i.val, by omega⟩
  have hreindex : rowSum (a.toRectangular.row r hr) = ∑ i, f i := by
    apply Fintype.sum_equiv (finCongr hdim)
    intro i
    rfl
  rw [hreindex, Fin.sum_univ_add, Fin.sum_univ_add]
  have hcap : (∑ i : Fin d, f (Fin.castAdd d (Fin.castAdd s i))) = N * d := by
    have he : ∀ i : Fin d, f (Fin.castAdd d (Fin.castAdd s i)) = N := by
      intro i
      dsimp only [f]
      rw [a.restoredRow_high hr hm]
      exact dite_eq_left i.isLt
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm d N]
  have hfree : (∑ i : Fin s, f (Fin.castAdd d (Fin.natAdd d i))) =
      rowSum (a.right.row (2 * m - r) (by omega)) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [a.restoredRow_high hr hm]
    simp only [Fin.val_castAdd, Fin.val_natAdd,
      dite_eq_right (by dsimp [d, s] at *; omega : ¬d + i.val < r - m),
      dite_eq_left (by dsimp [d, s] at *; omega : d + i.val < m)]
    apply a.right.entry_congr
    · rfl
    · change (r - m + i.val) - (r - m) = i.val
      omega
  have hzero : (∑ i : Fin d, f (Fin.natAdd (d + s) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [f]
    rw [a.restoredRow_high hr hm]
    simp only [Fin.val_natAdd,
      dite_eq_right (by dsimp [d, s] at *; omega : ¬d + s + i.val < r - m),
      dite_eq_right (by dsimp [d, s] at *; omega : ¬d + s + i.val < m)]
  rw [hcap, hfree, hzero, Nat.add_zero]

end CBetaE.PairedPattern

end
