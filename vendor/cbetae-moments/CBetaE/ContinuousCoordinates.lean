/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Proposition28
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Free coordinates for the continuous constrained arrays

The two triangular halves share one anti-diagonal of a square. Each selected
diagonal loses exactly one boundary coordinate. Restoring that coordinate from
the sum constraint specifies the coordinate measure used in equation (15).
-/

@[expose] public section

namespace CBetaE.Continuous

/-- All independent entries before imposing the row-sum constraints. -/
abbrev SquareIndex (m : ℕ) := Fin m × Fin m

/-- The anti-diagonal containing an entry. -/
def diagonalNumber {m : ℕ} (p : SquareIndex m) : ℕ := p.1.val + p.2.val

/-- The length of an anti-diagonal. -/
def diagonalSize {m : ℕ} (p : SquareIndex m) : ℕ :=
  if (diagonalNumber p) < m then (diagonalNumber p) + 1 else 2 * m - ((diagonalNumber p) + 1)

/-- All entries on the same anti-diagonal. -/
def diagonal {m : ℕ} (p : SquareIndex m) : Finset (SquareIndex m) :=
  Finset.univ.filter fun z => (diagonalNumber z) = (diagonalNumber p)

/-- One pivot on each source constraint diagonal `2*j*q-1`, `1 ≤ j < k`. -/
def IsPivot (k q : ℕ) (p : SquareIndex (k * q)) : Prop :=
  (p.1.val = 0 ∨ p.2.val + 1 = k * q) ∧
    ∃ j : Fin (k - 1), (diagonalNumber p) + 1 = 2 * ((j.val + 1) * q)

instance (k q : ℕ) : DecidablePred (IsPivot k q) := by
  intro p
  unfold IsPivot
  infer_instance

/-- Free coordinates after deleting the pivots. -/
def FreeIndex (k q : ℕ) := {p : SquareIndex (k * q) // ¬ IsPivot k q p}

instance (k q : ℕ) : Fintype (FreeIndex k q) := inferInstanceAs
  (Fintype {p : SquareIndex (k * q) // ¬ IsPivot k q p})

instance (k q : ℕ) : DecidableEq (FreeIndex k q) := inferInstanceAs
  (DecidableEq {p : SquareIndex (k * q) // ¬ IsPivot k q p})

theorem diagonalSize_pos {m : ℕ} (p : SquareIndex m) : 0 < (diagonalSize p) := by
  unfold diagonalSize diagonalNumber
  split_ifs <;> have := p.1.isLt <;> have := p.2.isLt <;> omega

theorem diagonalSize_le {m : ℕ} (p : SquareIndex m) : (diagonalSize p) ≤ m := by
  unfold diagonalSize diagonalNumber
  split_ifs <;> have := p.1.isLt <;> have := p.2.isLt <;> omega

/-- The common middle row has one pivot, rather than a duplicated pair. -/
theorem pivot_unique_on_diagonal {k q : ℕ} {p z : SquareIndex (k * q)}
    (hp : IsPivot k q p) (hz : IsPivot k q z) (he : (diagonalNumber z) = (diagonalNumber p)) :
    z = p := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h3 := z.1.isLt
  have h4 := z.2.isLt
  unfold diagonalNumber at he
  rcases hp.1 with hp | hp <;> rcases hz.1 with hz | hz
    <;> apply Prod.ext <;> apply Fin.ext <;> omega

theorem nonpivot_of_other {k q : ℕ} {p z : SquareIndex (k * q)}
    (hp : IsPivot k q p) (hz : z ∈ (diagonal p).erase p) : ¬ IsPivot k q z := by
  intro hzp
  have he : (diagonalNumber z) = (diagonalNumber p) :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
  exact (Finset.mem_erase.mp hz).1 (pivot_unique_on_diagonal hp hzp he)

/-- Reinsert each pivot using the sum of the remaining coordinates in its row. -/
noncomputable def restore {k q : ℕ} (x : FreeIndex k q → ℝ)
    (p : SquareIndex (k * q)) : ℝ :=
  if hp : IsPivot k q p then
    ((diagonalSize p) : ℝ) / 2 - ∑ z : ((diagonal p).erase p : Finset (SquareIndex (k * q))),
      x ⟨z.val, nonpivot_of_other hp z.property⟩
  else x ⟨p, hp⟩

@[simp]
theorem restore_free {k q : ℕ} (x : FreeIndex k q → ℝ) (p : FreeIndex k q) :
    restore x p.val = x p := by
  simp only [restore, dite_eq_right p.property]
  exact congrArg x (Subtype.ext rfl)

/-- Free-coordinate reconstruction is faithful. -/
theorem restore_injective (k q : ℕ) : Function.Injective (restore (k := k) (q := q)) := by
  intro x y hxy
  funext p
  have he := congrFun hxy p.val
  simpa only [restore_free] using he

/-- Reconstruction is affine, hence continuous in all free coordinates. -/
theorem continuous_restore_entry {k q : ℕ} (p : SquareIndex (k * q)) :
    Continuous (fun x : FreeIndex k q → ℝ => restore x p) := by
  unfold restore
  split_ifs
  · exact continuous_const.sub (continuous_finsetSum _ fun z _ => continuous_apply _)
  · exact continuous_apply _

theorem continuous_restore (k q : ℕ) : Continuous (restore (k := k) (q := q)) :=
  continuous_pi fun p => continuous_restore_entry p

end CBetaE.Continuous

end
