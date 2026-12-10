/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousPatterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The continuous chart satisfies the manuscript row sums -/

@[expose] public section

namespace CBetaE.Continuous

/-- A left row is exactly one lower anti-diagonal of the square. -/
def leftDiagonalEquiv {m r : ℕ} (hr : r ≤ m) :
    Fin r ≃ {p : SquareIndex m // diagonalNumber p + 1 = r} where
  toFun i := ⟨(⟨i.val, by omega⟩, ⟨r - 1 - i.val, by omega⟩), by
    dsimp [diagonalNumber]; omega⟩
  invFun p := ⟨p.val.1.val, by
    have := p.property; dsimp [diagonalNumber] at this; omega⟩
  left_inv i := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · have := p.property; dsimp [diagonalNumber] at this; dsimp; omega

/-- A right row is exactly one upper anti-diagonal of the square. -/
def rightDiagonalEquiv {m r : ℕ} (hr : r ≤ m) :
    Fin r ≃ {p : SquareIndex m // diagonalNumber p + 1 = 2 * m - r} where
  toFun i := ⟨(⟨m - r + i.val, by omega⟩, ⟨m - 1 - i.val, by omega⟩), by
    dsimp [diagonalNumber]; omega⟩
  invFun p := ⟨m - 1 - p.val.2.val, by
    have := p.property; have := p.val.1.isLt; have := p.val.2.isLt
    dsimp [diagonalNumber] at *; omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    all_goals
      have := p.property; have := p.val.1.isLt; have := p.val.2.isLt
      dsimp [diagonalNumber] at *; omega

theorem sum_leftRow {m r : ℕ} (y : SquareIndex m → ℝ) (hr : r ≤ m)
    (p : SquareIndex m) (hp : diagonalNumber p + 1 = r) :
    ∑ i, leftRow y r hr i = ∑ z ∈ diagonal p, y z := by
  have he : diagonal p = Finset.univ.filter (fun z : SquareIndex m =>
      diagonalNumber z + 1 = r) := by
    ext z
    simp only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [he, Finset.sum_subtype (p := fun z : SquareIndex m => diagonalNumber z + 1 = r)
    (Finset.univ.filter _) (by simp) y]
  simpa only [leftRow, leftDiagonalEquiv, Equiv.coe_fn_mk] using
    (Equiv.sum_comp (leftDiagonalEquiv hr) (fun z => y z.val))

theorem sum_rightRow {m r : ℕ} (y : SquareIndex m → ℝ) (hr : r ≤ m)
    (p : SquareIndex m) (hp : diagonalNumber p + 1 = 2 * m - r) :
    ∑ i, rightRow y r hr i = ∑ z ∈ diagonal p, y z := by
  have he : diagonal p = Finset.univ.filter (fun z : SquareIndex m =>
      diagonalNumber z + 1 = 2 * m - r) := by
    ext z
    simp only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [he, Finset.sum_subtype (p := fun z : SquareIndex m => diagonalNumber z + 1 = 2 * m - r)
    (Finset.univ.filter _) (by simp) y]
  simpa only [rightRow, rightDiagonalEquiv, Equiv.coe_fn_mk] using
    (Equiv.sum_comp (rightDiagonalEquiv hr) (fun z => y z.val))

theorem restore_leftRow_sum {k q : ℕ} (hq : 0 < q) (x : FreeIndex k q → ℝ)
    (j : ℕ) (hj : 0 < j) (hjk : 2 * j ≤ k) :
    ∑ i, leftRow (restore x) (2 * (j * q))
      (by nlinarith) i = (j * q : ℕ) := by
  let a : Fin (k - 1) := ⟨j - 1, by omega⟩
  let p := pivotPosition hq a
  have hd : diagonalNumber p + 1 = 2 * (j * q) := by
    simp only [p, pivotPosition_diagonal, a, Nat.sub_add_cancel hj]
  have hr : 2 * (j * q) ≤ k * q := by nlinarith
  have hs : diagonalSize p = 2 * (j * q) := by
    unfold diagonalSize
    split_ifs <;> omega
  rw [sum_leftRow _ hr p hd, restore_diagonal_sum x p (isPivot_pivotPosition hq a), hs]
  push_cast
  ring

theorem restore_rightRow_sum {k q : ℕ} (hq : 0 < q) (x : FreeIndex k q → ℝ)
    (j : ℕ) (hj : 0 < j) (hjk : 2 * j ≤ k) :
    ∑ i, rightRow (restore x) (2 * (j * q))
      (by nlinarith) i = (j * q : ℕ) := by
  let a : Fin (k - 1) := ⟨k - j - 1, by omega⟩
  let p := pivotPosition hq a
  have hk : j ≤ k := by omega
  have hkj : 0 < k - j := by omega
  have hd : diagonalNumber p + 1 = 2 * (k * q) - 2 * (j * q) := by
    have h := pivotPosition_diagonal hq a
    dsimp only [a] at h
    rw [Nat.sub_add_cancel hkj, Nat.sub_mul] at h
    change diagonalNumber p + 1 = _ at h
    omega
  have hr : 2 * (j * q) ≤ k * q := by nlinarith
  have hs : diagonalSize p = 2 * (j * q) := by
    unfold diagonalSize
    split_ifs <;> omega
  rw [sum_rightRow _ hr p hd, restore_diagonal_sum x p (isPivot_pivotPosition hq a), hs]
  push_cast
  ring

/-- The two families printed in Definition 3.1, with the middle row shared. -/
def HasRowConstraints (k q : ℕ) (y : SquareIndex (k * q) → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ hjk : 2 * j ≤ k,
    (∑ i, leftRow y (2 * (j * q)) (by nlinarith) i) = (j * q : ℕ) ∧
    (∑ i, rightRow y (2 * (j * q)) (by nlinarith) i) = (j * q : ℕ)

theorem restore_rowConstraints {k q : ℕ} (hq : 0 < q) (x : FreeIndex k q → ℝ) :
    HasRowConstraints k q (restore x) :=
  fun j hj hjk => ⟨restore_leftRow_sum hq x j hj hjk,
    restore_rightRow_sum hq x j hj hjk⟩

/-- The affine chart imposes precisely the source constraints, in both directions. -/
theorem diagonalConstraints_iff_rowConstraints {k q : ℕ} (hq : 0 < q)
    (y : SquareIndex (k * q) → ℝ) :
    HasDiagonalConstraints k q y ↔ HasRowConstraints k q y := by
  constructor
  · intro hy
    have h := restore_rowConstraints hq (restrict y)
    rwa [restore_restrict y hy] at h
  · intro hy p hp
    obtain ⟨a, ha⟩ := hp.2
    let j := a.val + 1
    have hj : 0 < j := by omega
    have hjk : j < k := by have := a.isLt; omega
    have hd : diagonalNumber p + 1 = 2 * (j * q) := ha
    by_cases h : 2 * j ≤ k
    · have hr : 2 * (j * q) ≤ k * q := by nlinarith
      have hs : diagonalSize p = 2 * (j * q) := by
        unfold diagonalSize
        split_ifs <;> omega
      rw [← sum_leftRow y hr p hd, (hy j hj h).1, hs]
      push_cast
      ring
    · have hsub : j ≤ k := by omega
      have hj' : 0 < k - j := by omega
      have hjk' : 2 * (k - j) ≤ k := by omega
      have hr : 2 * ((k - j) * q) ≤ k * q := by nlinarith
      have he : (k - j) * q = k * q - j * q := Nat.sub_mul k j q
      have hb : j * q ≤ k * q := Nat.mul_le_mul_right q hsub
      have hd' : diagonalNumber p + 1 = 2 * (k * q) - 2 * ((k - j) * q) := by
        omega
      have hs : diagonalSize p = 2 * ((k - j) * q) := by
        unfold diagonalSize
        split_ifs <;> (have := Nat.mul_le_mul_right q (by omega : k ≤ 2 * j); omega)
      rw [← sum_rightRow y hr p hd', (hy (k - j) hj' hjk').2, hs]
      push_cast
      ring

end CBetaE.Continuous

end
