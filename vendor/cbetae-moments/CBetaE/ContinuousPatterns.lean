/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousDimension
public import Mathlib.Topology.Order.Compact

/-! # Continuous patterns and the exact affine sum constraints -/

@[expose] public section

namespace CBetaE.Continuous

/-- Restrict a full array to the free coordinates. -/
def restrict {k q : ℕ} (y : SquareIndex (k * q) → ℝ) : FreeIndex k q → ℝ :=
  fun p => y p.val

/-- The row-sum constraint on each selected diagonal. -/
def HasDiagonalConstraints (k q : ℕ) (y : SquareIndex (k * q) → ℝ) : Prop :=
  ∀ p, IsPivot k q p → ∑ z ∈ diagonal p, y z = (diagonalSize p : ℝ) / 2

/-- Every restored pivot satisfies its exact source sum constraint. -/
theorem restore_diagonal_sum {k q : ℕ} (x : FreeIndex k q → ℝ)
    (p : SquareIndex (k * q)) (hp : IsPivot k q p) :
    ∑ z ∈ diagonal p, restore x z = (diagonalSize p : ℝ) / 2 := by
  have hmem : p ∈ diagonal p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have he : (∑ z ∈ (diagonal p).erase p, restore x z) =
      ∑ z : ((diagonal p).erase p : Finset (SquareIndex (k * q))),
        x ⟨z.val, nonpivot_of_other hp z.property⟩ := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro z _
    exact restore_free x ⟨z.val, nonpivot_of_other hp z.property⟩
  rw [← Finset.sum_erase_add (diagonal p) (restore x) hmem, he]
  simp only [restore, dite_eq_left hp]
  ring

theorem restore_has_constraints {k q : ℕ} (x : FreeIndex k q → ℝ) :
    HasDiagonalConstraints k q (restore x) := restore_diagonal_sum x

/-- Restriction and restoration are inverse on the full constrained affine space. -/
theorem restore_restrict {k q : ℕ} (y : SquareIndex (k * q) → ℝ)
    (hy : HasDiagonalConstraints k q y) : restore (restrict y) = y := by
  funext p
  by_cases hp : IsPivot k q p
  · have hmem : p ∈ diagonal p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simp only [restore, dite_eq_left hp, restrict]
    rw [Finset.sum_coe_sort, ← hy p hp, ← Finset.sum_erase_add (diagonal p) y hmem]
    ring
  · exact restore_free (restrict y) ⟨p, hp⟩

theorem restrict_restore {k q : ℕ} (x : FreeIndex k q → ℝ) : restrict (restore x) = x := by
  funext p
  exact restore_free x p

/-- An explicit affine-coordinate equivalence, with no unproved reconstruction input. -/
noncomputable def constrainedCoordinatesEquiv (k q : ℕ) :
    (FreeIndex k q → ℝ) ≃ {y : SquareIndex (k * q) → ℝ // HasDiagonalConstraints k q y} where
  toFun x := ⟨restore x, restore_has_constraints x⟩
  invFun y := restrict y.val
  left_inv := restrict_restore
  right_inv y := Subtype.ext (restore_restrict y.val y.property)

/-- The increasing triangular side, indexed by row length. -/
def leftRow {m : ℕ} (y : SquareIndex m → ℝ) (r : ℕ) (_hr : r ≤ m) (i : Fin r) : ℝ :=
  y (⟨i.val, by omega⟩, ⟨r - 1 - i.val, by omega⟩)

/-- The decreasing triangular side, with the same shared middle row. -/
def rightRow {m : ℕ} (y : SquareIndex m → ℝ) (r : ℕ) (_hr : r ≤ m) (i : Fin r) : ℝ :=
  y (⟨m - r + i.val, by omega⟩, ⟨m - 1 - i.val, by omega⟩)

theorem middle_row_eq {m : ℕ} (y : SquareIndex m → ℝ) :
    leftRow y m le_rfl = rightRow y m le_rfl := by
  funext i
  unfold leftRow rightRow
  apply congrArg y
  apply Prod.ext <;> apply Fin.ext <;> simp

/-- Interlacing of two consecutive real rows. -/
def Interlaces {n : ℕ} (lower : Fin n → ℝ) (upper : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, upper i.succ ≤ lower i ∧ lower i ≤ upper i.castSucc

/-- The compact continuous polytope, expressed in the actual free coordinates. -/
def region (k q : ℕ) : Set (FreeIndex k q → ℝ) :=
  {x | (∀ p, 0 ≤ restore x p ∧ restore x p ≤ 1) ∧
    (∀ r (hr : r < k * q),
      Interlaces (leftRow (restore x) r (by omega)) (leftRow (restore x) (r + 1) hr)) ∧
    (∀ r (hr : r < k * q),
      Interlaces (rightRow (restore x) r (by omega)) (rightRow (restore x) (r + 1) hr))}

theorem continuous_leftRow_entry {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Continuous (fun x : FreeIndex k q → ℝ => leftRow (restore x) r hr i) :=
  continuous_restore_entry _

theorem continuous_rightRow_entry {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Continuous (fun x : FreeIndex k q → ℝ => rightRow (restore x) r hr i) :=
  continuous_restore_entry _

/-- The inequalities defining the region are closed affine inequalities. -/
theorem isClosed_region (k q : ℕ) : IsClosed (region k q) := by
  unfold region Interlaces
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro p
    exact (isClosed_le continuous_const (continuous_restore_entry p)).inter
      (isClosed_le (continuous_restore_entry p) continuous_const)
  · apply IsClosed.inter
    · apply isClosed_iInter; intro r
      apply isClosed_iInter; intro hr
      apply isClosed_iInter; intro i
      exact (isClosed_le (continuous_leftRow_entry _ _ _) (continuous_leftRow_entry _ _ _)).inter
        (isClosed_le (continuous_leftRow_entry _ _ _) (continuous_leftRow_entry _ _ _))
    · apply isClosed_iInter; intro r
      apply isClosed_iInter; intro hr
      apply isClosed_iInter; intro i
      exact (isClosed_le (continuous_rightRow_entry _ _ _) (continuous_rightRow_entry _ _ _)).inter
        (isClosed_le (continuous_rightRow_entry _ _ _) (continuous_rightRow_entry _ _ _))

theorem region_subset_cube (k q : ℕ) : region k q ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
  intro x hx
  constructor
  · intro p
    simpa only [restore_free] using (hx.1 p.val).1
  · intro p
    simpa only [restore_free] using (hx.1 p.val).2

theorem isCompact_region (k q : ℕ) : IsCompact (region k q) :=
  isCompact_Icc.of_isClosed_subset (isClosed_region k q) (region_subset_cube k q)

end CBetaE.Continuous

end
