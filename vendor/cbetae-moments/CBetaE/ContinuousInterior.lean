/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousRowSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A strict interior point for the constrained polytope -/

@[expose] public section

namespace CBetaE.Continuous

theorem card_diagonal {m : ℕ} (p : SquareIndex m) :
    (diagonal p).card = diagonalSize p := by
  by_cases h : diagonalNumber p + 1 ≤ m
  · have he := Fintype.card_congr (leftDiagonalEquiv h)
    rw [Fintype.card_fin, Fintype.card_of_subtype (diagonal p)] at he
    · unfold diagonalSize
      rw [ite_eq_left (by omega)]
      exact he.symm
    · intro z
      simp only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · have hsize : 2 * m - (diagonalNumber p + 1) ≤ m := by omega
    have hsmall : diagonalNumber p + 1 ≤ 2 * m := by
      have := p.1.isLt; have := p.2.isLt; unfold diagonalNumber; omega
    have he := Fintype.card_congr (rightDiagonalEquiv hsize)
    rw [Fintype.card_fin, Fintype.card_of_subtype (diagonal p)] at he
    · unfold diagonalSize
      rw [ite_eq_right (by omega)]
      exact he.symm
    · intro z
      simp only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and]
      omega

theorem sum_diagonal_difference {m : ℕ} (p : SquareIndex m) :
    ∑ z ∈ diagonal p, ((z.2.val : ℝ) - z.1.val) = 0 := by
  have h : (∑ z ∈ diagonal p, ((z.2.val : ℝ) - z.1.val)) =
      ∑ z ∈ diagonal p, ((z.1.val : ℝ) - z.2.val) := by
    apply Finset.sum_equiv (Equiv.prodComm _ _)
    · intro z
      unfold diagonal
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (z.1.val + z.2.val = diagonalNumber p) ↔
        (z.2.val + z.1.val = diagonalNumber p)
      omega
    · intro z _
      rfl
  have hn : (∑ z ∈ diagonal p, ((z.1.val : ℝ) - z.2.val)) =
      -(∑ z ∈ diagonal p, ((z.2.val : ℝ) - z.1.val)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  linarith

/-- Symmetric rows, with a fixed positive gap between consecutive levels. -/
noncomputable def centreArray (m : ℕ) (p : SquareIndex m) : ℝ :=
  1 / 2 + ((p.2.val : ℝ) - p.1.val) / (4 * ((m : ℝ) + 1))

theorem centreArray_constraints (k q : ℕ) :
    HasDiagonalConstraints k q (centreArray (k * q)) := by
  intro p _hp
  simp only [centreArray, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_diagonal_difference, zero_div, add_zero, Finset.sum_const,
    nsmul_eq_mul, card_diagonal]
  ring

noncomputable def centre (k q : ℕ) : FreeIndex k q → ℝ :=
  restrict (centreArray (k * q))

theorem restore_centre (k q : ℕ) : restore (centre k q) = centreArray (k * q) :=
  restore_restrict _ (centreArray_constraints k q)

theorem centreArray_bounds {m : ℕ} (p : SquareIndex m) :
    0 < centreArray m p ∧ centreArray m p < 1 := by
  have hi : (p.1.val : ℝ) < m := by exact_mod_cast p.1.isLt
  have hj : (p.2.val : ℝ) < m := by exact_mod_cast p.2.isLt
  have hi0 : (0 : ℝ) ≤ p.1.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ p.2.val := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
  unfold centreArray
  have hlo : -(1 / 2 : ℝ) < ((p.2.val : ℝ) - p.1.val) / (4 * ((m : ℝ) + 1)) :=
    (lt_div_iff₀ hd).mpr (by linarith)
  have hhi : ((p.2.val : ℝ) - p.1.val) / (4 * ((m : ℝ) + 1)) < (1 / 2 : ℝ) :=
    (div_lt_iff₀ hd).mpr (by linarith)
  constructor <;> linarith

theorem centreArray_leftRow {m r : ℕ} (hr : r ≤ m) (i : Fin r) :
    leftRow (centreArray m) r hr i =
      1 / 2 + ((r : ℝ) - 1 - 2 * i.val) / (4 * ((m : ℝ) + 1)) := by
  unfold leftRow centreArray
  have hi : i.val ≤ r - 1 := by omega
  rw [Nat.cast_sub hi, Nat.cast_sub (by omega : 1 ≤ r)]
  ring

theorem centreArray_rightRow {m r : ℕ} (hr : r ≤ m) (i : Fin r) :
    rightRow (centreArray m) r hr i =
      1 / 2 + ((r : ℝ) - 1 - 2 * i.val) / (4 * ((m : ℝ) + 1)) := by
  unfold rightRow centreArray
  have hi : i.val ≤ m - 1 := by omega
  rw [Nat.cast_sub hi, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_add, Nat.cast_sub hr]
  ring

/-- Strict inequalities defining the interior; all sum constraints remain exact. -/
def strictRegion (k q : ℕ) : Set (FreeIndex k q → ℝ) :=
  {x | (∀ p, 0 < restore x p ∧ restore x p < 1) ∧
    (∀ r (hr : r < k * q) (i : Fin r),
      leftRow (restore x) (r + 1) hr i.succ < leftRow (restore x) r (by omega) i ∧
      leftRow (restore x) r (by omega) i < leftRow (restore x) (r + 1) hr i.castSucc) ∧
    (∀ r (hr : r < k * q) (i : Fin r),
      rightRow (restore x) (r + 1) hr i.succ < rightRow (restore x) r (by omega) i ∧
      rightRow (restore x) r (by omega) i < rightRow (restore x) (r + 1) hr i.castSucc)}

theorem centre_mem_strictRegion (k q : ℕ) : centre k q ∈ strictRegion k q := by
  have hd : (0 : ℝ) < 4 * ((k * q : ℕ) + 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [restore_centre]
    exact centreArray_bounds p
  · intro r hr i
    rw [restore_centre]
    simp only [centreArray_leftRow, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    constructor <;> (rw [add_lt_add_iff_left]; apply (div_lt_div_iff_of_pos_right hd).mpr; linarith)
  · intro r hr i
    rw [restore_centre]
    simp only [centreArray_rightRow, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    constructor <;> (rw [add_lt_add_iff_left]; apply (div_lt_div_iff_of_pos_right hd).mpr; linarith)

end CBetaE.Continuous

end
