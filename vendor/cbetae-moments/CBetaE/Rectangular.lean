/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Signatures

/-!
# Rectangular top rows and their forced entries

The rectangular top row has `m` entries equal to `N`, followed by `m` zeros.
These are the unconstrained arrays underlying Lemma 2.6 of arXiv:2011.10323v3.
-/

@[expose] public section

namespace CBetaE

/-- A non-negative GT pattern with top row `(N^m, 0^m)`. -/
structure RectangularPattern (N m : ℕ) extends GTPattern (2 * m) where
  top : ∀ i : Fin (2 * m), row (2 * m) le_rfl i = if i.val < m then N else 0

/-- Two bounded non-negative GT patterns sharing their top row. -/
structure PairedPattern (N m : ℕ) where
  left : GTPattern m
  right : GTPattern m
  top_eq : ∀ i : Fin m, left.row m le_rfl i = right.row m le_rfl i
  left_le : ∀ r hr i, left.row r hr i ≤ N
  right_le : ∀ r hr i, right.row r hr i ≤ N

namespace PairedPattern

@[ext]
theorem ext {N m : ℕ} {a b : PairedPattern N m}
    (hl : a.left = b.left) (hr : a.right = b.right) : a = b := by
  cases a
  cases b
  cases hl
  cases hr
  rfl

end PairedPattern

namespace RectangularPattern

@[ext]
theorem ext {N m : ℕ} {a b : RectangularPattern N m}
    (he : a.toGTPattern = b.toGTPattern) : a = b := by
  cases a
  cases b
  cases he
  rfl

/-- Every entry is bounded by the top-row value `N`. -/
theorem entry_le {N m : ℕ} (a : RectangularPattern N m) (r c : ℕ)
    (hr : r ≤ 2 * m) (hc : c < r) : a.entry r c hr hc ≤ N := by
  have hu := a.toGTPattern.entry_le_above r c (2 * m - r) (by omega) hc
  have he : a.entry (r + (2 * m - r)) c (by omega) (by omega) =
      a.row (2 * m) le_rfl ⟨c, by omega⟩ :=
    a.toGTPattern.entry_congr _ _ _ _ (by omega) rfl
  rw [he, a.top] at hu
  simp only at hu
  split_ifs at hu <;> omega

/-- The northwest triangle consists of fixed entries equal to `N`. -/
theorem entry_eq_cap {N m : ℕ} (a : RectangularPattern N m) (r c : ℕ)
    (hr : r ≤ 2 * m) (hc : c < r) (hfixed : c + m < r) :
    a.entry r c hr hc = N := by
  apply Nat.le_antisymm (a.entry_le r c hr hc)
  have hl := a.toGTPattern.above_le_entry r c (2 * m - r) (by omega) hc
  have he : a.entry (r + (2 * m - r)) (c + (2 * m - r)) (by omega) (by omega) =
      a.row (2 * m) le_rfl ⟨c + (2 * m - r), by omega⟩ :=
    a.toGTPattern.entry_congr _ _ _ _ (by omega) rfl
  rw [he, a.top] at hl
  simp only at hl
  rw [ite_eq_left (by omega)] at hl
  exact hl

/-- The northeast triangle consists of fixed zero entries. -/
theorem entry_eq_zero {N m : ℕ} (a : RectangularPattern N m) (r c : ℕ)
    (hr : r ≤ 2 * m) (hc : c < r) (hfixed : m ≤ c) :
    a.entry r c hr hc = 0 := by
  have hu := a.toGTPattern.entry_le_above r c (2 * m - r) (by omega) hc
  have he : a.entry (r + (2 * m - r)) c (by omega) (by omega) =
      a.row (2 * m) le_rfl ⟨c, by omega⟩ :=
    a.toGTPattern.entry_congr _ _ _ _ (by omega) rfl
  rw [he, a.top] at hu
  simp only at hu
  rw [ite_eq_right (by omega)] at hu
  exact Nat.eq_zero_of_le_zero hu

end RectangularPattern

end CBetaE

end
