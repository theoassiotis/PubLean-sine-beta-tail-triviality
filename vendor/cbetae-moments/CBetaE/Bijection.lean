/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Rectangular

/-!
# Removing the two fixed triangles

Explicit maps underlying Lemma 2.6 of arXiv:2011.10323v3. Row-sum constraints
are handled separately from the unconstrained coordinate equivalence.
-/

@[expose] public section

namespace CBetaE

namespace RectangularPattern

/-- The increasing side is the bottom half of the original triangle. -/
def leftPattern {N m : ℕ} (a : RectangularPattern N m) : GTPattern m where
  row r hr := a.row r (by omega)
  interlaces r hr := a.interlaces r (by omega)

/-- The decreasing side consists of the free entries in the upper half. -/
def rightPattern {N m : ℕ} (a : RectangularPattern N m) : GTPattern m where
  row r hr i := a.entry (2 * m - r) (i.val + (m - r)) (by omega) (by omega)
  interlaces r hr i := by
    change a.entry (2 * m - (r + 1)) (i.val + 1 + (m - (r + 1))) _ _ ≤
      a.entry (2 * m - r) (i.val + (m - r)) _ _ ∧
      a.entry (2 * m - r) (i.val + (m - r)) _ _ ≤
      a.entry (2 * m - (r + 1)) (i.val + (m - (r + 1))) _ _
    constructor
    · have hi := (a.toGTPattern.interlaces_entry
        (r := 2 * m - (r + 1)) (c := i.val + (m - r)) (by omega) (by omega)).2
      convert hi using 1 <;> apply a.toGTPattern.entry_congr <;> omega
    · have hi := (a.toGTPattern.interlaces_entry
        (r := 2 * m - (r + 1)) (c := i.val + (m - (r + 1)))
        (by omega) (by omega)).1
      convert hi using 1
      apply a.toGTPattern.entry_congr <;> omega

/-- Delete the fixed `N` and zero triangles, retaining both free sides. -/
def toPaired {N m : ℕ} (a : RectangularPattern N m) : PairedPattern N m where
  left := a.leftPattern
  right := a.rightPattern
  top_eq i := by
    change a.entry m i.val (by omega) i.isLt =
      a.entry (2 * m - m) (i.val + (m - m)) (by omega) (by omega)
    apply a.toGTPattern.entry_congr <;> omega
  left_le r hr i := a.entry_le r i.val (by omega) i.isLt
  right_le r hr i := a.entry_le _ _ _ _

end RectangularPattern

namespace PairedPattern

/-- Reinsert the fixed triangles around the two free sides. -/
def restoredRow {N m : ℕ} (a : PairedPattern N m) (r : ℕ) (hr : r ≤ 2 * m) :
    Fin r → ℕ := fun i =>
  if hl : r ≤ m then a.left.row r hl i
  else if hcap : i.val < r - m then N
  else if hz : i.val < m then
    a.right.entry (2 * m - r) (i.val - (r - m)) (by omega) (by omega)
  else 0

theorem restoredRow_lower {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ m) (i : Fin r) :
    a.restoredRow r (by omega) i = a.left.row r hr i := by
  simp only [restoredRow, dite_eq_left hr]

theorem restoredRow_upper_cap {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ 2 * m) (hm : m < r) (i : Fin r) (hi : i.val < r - m) :
    a.restoredRow r hr i = N := by
  simp only [restoredRow, dite_eq_right (by omega : ¬r ≤ m), dite_eq_left hi]

theorem restoredRow_upper_free {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ 2 * m) (hm : m < r) (i : Fin r)
    (hlo : r - m ≤ i.val) (hhi : i.val < m) :
    a.restoredRow r hr i =
      a.right.entry (2 * m - r) (i.val - (r - m)) (by omega) (by omega) := by
  simp only [restoredRow, dite_eq_right (by omega : ¬r ≤ m), dite_eq_right (by omega : ¬i.val < r - m),
    dite_eq_left hhi]

theorem restoredRow_upper_zero {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ 2 * m) (hm : m < r) (i : Fin r) (hi : m ≤ i.val) :
    a.restoredRow r hr i = 0 := by
  simp only [restoredRow, dite_eq_right (by omega : ¬r ≤ m),
    dite_eq_right (by omega : ¬i.val < r - m), dite_eq_right (by omega : ¬i.val < m)]

/-- The upper-half formula also holds at the shared middle row. -/
theorem restoredRow_high {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ 2 * m) (hm : m ≤ r) (i : Fin r) :
    a.restoredRow r hr i =
      if hcap : i.val < r - m then N
      else if hz : i.val < m then
        a.right.entry (2 * m - r) (i.val - (r - m)) (by omega) (by omega)
      else 0 := by
  by_cases he : r = m
  · subst r
    rw [a.restoredRow_lower le_rfl, a.top_eq]
    split_ifs with hcap hz
    · omega
    · change a.right.entry m i.val le_rfl i.isLt = _
      apply a.right.entry_congr <;> omega
    · omega
  · simp only [restoredRow, dite_eq_right (by omega : ¬r ≤ m)]

theorem restoredRow_le {N m : ℕ} (a : PairedPattern N m)
    {r : ℕ} (hr : r ≤ 2 * m) (i : Fin r) : a.restoredRow r hr i ≤ N := by
  unfold restoredRow
  split
  · exact a.left_le _ _ _
  · split
    · exact le_refl N
    · split
      · exact a.right_le _ _ _
      · exact Nat.zero_le N

/-- Restoring the fixed triangles preserves all interlacing inequalities. -/
theorem restoredRow_interlaces {N m : ℕ} (a : PairedPattern N m)
    (r : ℕ) (hr : r < 2 * m) :
    Interlaces (a.restoredRow r (by omega)) (a.restoredRow (r + 1) hr) := by
  intro i
  by_cases hl : r < m
  · simpa only [a.restoredRow_lower (by omega : r ≤ m),
      a.restoredRow_lower (by omega : r + 1 ≤ m)] using a.left.interlaces r hl i
  · have hm : m ≤ r := by omega
    constructor
    · by_cases hcap : i.val < r - m
      · rw [a.restoredRow_high hr (by omega), a.restoredRow_high (by omega) hm]
        simp only [Fin.val_succ, dite_eq_left (by omega : i.val + 1 < r + 1 - m),
          dite_eq_left hcap]
        exact le_refl N
      · by_cases hz : m ≤ i.val + 1
        · rw [a.restoredRow_high hr (by omega)]
          simp only [Fin.val_succ,
            dite_eq_right (by omega : ¬i.val + 1 < r + 1 - m),
            dite_eq_right (by omega : ¬i.val + 1 < m)]
          exact Nat.zero_le _
        · rw [a.restoredRow_high hr (by omega), a.restoredRow_high (by omega) hm]
          simp only [Fin.val_succ,
            dite_eq_right (by omega : ¬i.val + 1 < r + 1 - m), dite_eq_right hcap,
            dite_eq_left (by omega : i.val + 1 < m), dite_eq_left (by omega : i.val < m)]
          have hi := (a.right.interlaces_entry (r := 2 * m - (r + 1))
            (c := i.val - (r - m)) (by omega) (by omega)).2
          convert hi using 1 <;> apply a.right.entry_congr <;> omega
    · by_cases hcap : i.val < r + 1 - m
      · rw [a.restoredRow_high hr (by omega)]
        simp only [Fin.val_castSucc, dite_eq_left hcap]
        exact a.restoredRow_le _ _
      · by_cases hz : m ≤ i.val
        · rw [a.restoredRow_high hr (by omega), a.restoredRow_high (by omega) hm]
          simp only [Fin.val_castSucc, dite_eq_right hcap,
            dite_eq_right (by omega : ¬i.val < r - m), dite_eq_right (by omega : ¬i.val < m)]
          exact le_refl 0
        · rw [a.restoredRow_high hr (by omega), a.restoredRow_high (by omega) hm]
          simp only [Fin.val_castSucc, dite_eq_right hcap,
            dite_eq_right (by omega : ¬i.val < r - m), dite_eq_left (by omega : i.val < m)]
          have hi := (a.right.interlaces_entry (r := 2 * m - (r + 1))
            (c := i.val - (r + 1 - m)) (by omega) (by omega)).1
          convert hi using 1
          apply a.right.entry_congr <;> omega

/-- Restore the original triangle and its rectangular top row. -/
def toRectangular {N m : ℕ} (a : PairedPattern N m) : RectangularPattern N m where
  row := a.restoredRow
  interlaces := a.restoredRow_interlaces
  top i := by
    rw [a.restoredRow_high le_rfl (by omega)]
    have hsub : 2 * m - m = m := by omega
    simp only [hsub, Nat.sub_self]
    by_cases hi : i.val < m
    · simp only [dite_eq_left hi, ite_eq_left hi]
    · simp only [dite_eq_right hi, ite_eq_right hi]

end PairedPattern

namespace RectangularPattern

/-- Deleting and then restoring the fixed triangles changes no entry. -/
theorem toPaired_toRectangular {N m : ℕ} (a : RectangularPattern N m) :
    a.toPaired.toRectangular = a := by
  apply RectangularPattern.ext
  apply GTPattern.ext
  intro r hr i
  change a.toPaired.restoredRow r hr i = a.row r hr i
  by_cases hl : r ≤ m
  · exact a.toPaired.restoredRow_lower hl i
  · by_cases hc : i.val < r - m
    · rw [a.toPaired.restoredRow_upper_cap hr (by omega) i hc]
      exact (a.entry_eq_cap r i.val hr i.isLt (by omega)).symm
    · by_cases hz : i.val < m
      · rw [a.toPaired.restoredRow_upper_free hr (by omega) i (by omega) hz]
        change a.entry (2 * m - (2 * m - r))
          ((i.val - (r - m)) + (m - (2 * m - r))) (by omega) (by omega) =
          a.entry r i.val hr i.isLt
        apply a.toGTPattern.entry_congr <;> omega
      · rw [a.toPaired.restoredRow_upper_zero hr (by omega) i (by omega)]
        exact (a.entry_eq_zero r i.val hr i.isLt (by omega)).symm

end RectangularPattern

namespace PairedPattern

/-- Restoring and deleting the fixed triangles changes neither free side. -/
theorem toRectangular_toPaired {N m : ℕ} (a : PairedPattern N m) :
    a.toRectangular.toPaired = a := by
  apply PairedPattern.ext
  · apply GTPattern.ext
    intro r hr i
    exact a.restoredRow_lower hr i
  · apply GTPattern.ext
    intro r hr i
    change a.restoredRow (2 * m - r) (by omega) ⟨i.val + (m - r), by omega⟩ =
      a.right.entry r i.val hr i.isLt
    rw [a.restoredRow_high (by omega) (by omega)]
    simp only [dite_eq_right (by omega : ¬i.val + (m - r) < 2 * m - r - m),
      dite_eq_left (by omega : i.val + (m - r) < m)]
    apply a.right.entry_congr <;> omega

end PairedPattern

/-- The unconstrained coordinate equivalence behind Lemma 2.6. -/
def rectangularEquivPaired (N m : ℕ) : RectangularPattern N m ≃ PairedPattern N m where
  toFun := RectangularPattern.toPaired
  invFun := PairedPattern.toRectangular
  left_inv := RectangularPattern.toPaired_toRectangular
  right_inv := PairedPattern.toRectangular_toPaired

end CBetaE

end
