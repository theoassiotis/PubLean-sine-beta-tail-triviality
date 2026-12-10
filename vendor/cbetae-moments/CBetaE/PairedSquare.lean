/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.LatticeRestoration

/-! # Exact square coordinates of the discrete paired arrays -/

@[expose] public section

namespace CBetaE.Continuous

def leftPosition {m r : ℕ} (hr : r ≤ m) (i : Fin r) : SquareIndex m :=
  (⟨i.val, by omega⟩, ⟨r - 1 - i.val, by omega⟩)

def rightPosition {m r : ℕ} (hr : r ≤ m) (i : Fin r) : SquareIndex m :=
  (⟨m - r + i.val, by omega⟩, ⟨m - 1 - i.val, by omega⟩)

theorem leftPosition_diagonal {m r : ℕ} (hr : r ≤ m) (i : Fin r) :
    diagonalNumber (leftPosition hr i) + 1 = r := by
  dsimp [diagonalNumber, leftPosition]
  omega

theorem rightPosition_diagonal {m r : ℕ} (hr : r ≤ m) (i : Fin r) :
    diagonalNumber (rightPosition hr i) + 1 = 2 * m - r := by
  dsimp [diagonalNumber, rightPosition]
  omega

/-- Read the lower or upper anti-diagonal from its actual discrete half. -/
def pairedSquare {N m : ℕ} (a : PairedPattern N m) (p : SquareIndex m) : ℕ :=
  if h : diagonalNumber p < m then
    a.left.entry (diagonalNumber p + 1) p.1.val (by omega)
      (by unfold diagonalNumber; omega)
  else a.right.entry (2 * m - (diagonalNumber p + 1)) (m - 1 - p.2.val)
    (by have := p.1.isLt; have := p.2.isLt; unfold diagonalNumber at *; omega)
    (by have := p.1.isLt; have := p.2.isLt; unfold diagonalNumber at *; omega)

theorem pairedSquare_left {N m r : ℕ} (a : PairedPattern N m) (hr : r ≤ m) (i : Fin r) :
    pairedSquare a (leftPosition hr i) = a.left.row r hr i := by
  have hd := leftPosition_diagonal hr i
  have h : diagonalNumber (leftPosition hr i) < m := by omega
  rw [pairedSquare, dite_eq_left h]
  change a.left.entry _ _ _ _ = a.left.entry r i.val hr i.isLt
  apply GTPattern.entry_congr
  · omega
  · rfl

theorem pairedSquare_right {N m r : ℕ} (a : PairedPattern N m) (hr : r ≤ m) (i : Fin r) :
    pairedSquare a (rightPosition hr i) = a.right.row r hr i := by
  have hd := rightPosition_diagonal hr i
  have hi := i.isLt
  by_cases h : diagonalNumber (rightPosition hr i) < m
  · have hrm : r = m := by omega
    subst r
    have he : rightPosition (m := m) le_rfl i = leftPosition le_rfl i := by
      apply Prod.ext <;> apply Fin.ext <;> simp [rightPosition, leftPosition]
    rw [he, pairedSquare_left]
    exact a.top_eq i
  · rw [pairedSquare, dite_eq_right h]
    change a.right.entry _ _ _ _ = a.right.entry r i.val hr i.isLt
    apply GTPattern.entry_congr
    · omega
    · dsimp [rightPosition]
      omega

theorem pairedSquare_le {N m : ℕ} (a : PairedPattern N m) (p : SquareIndex m) :
    pairedSquare a p ≤ N := by
  unfold pairedSquare GTPattern.entry
  split_ifs
  · exact a.left_le _ _ _
  · exact a.right_le _ _ _

theorem pairedSquare_injective (N m : ℕ) :
    Function.Injective (pairedSquare (N := N) (m := m)) := by
  intro a b hab
  apply PairedPattern.ext
  · apply GTPattern.ext
    intro r hr i
    have he := congrFun hab (leftPosition hr i)
    simpa only [pairedSquare_left] using he
  · apply GTPattern.ext
    intro r hr i
    have he := congrFun hab (rightPosition hr i)
    simpa only [pairedSquare_right] using he

end CBetaE.Continuous

end
