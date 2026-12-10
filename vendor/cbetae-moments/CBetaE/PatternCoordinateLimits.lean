/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternToGrid
public import CBetaE.CoefficientMeasure

/-! # From convergent free coordinates to every source row and endpoint -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE.Continuous

theorem restore_normalisedSquare {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) : restore (restrict (normalisedSquare a.val)) = normalisedSquare a.val :=
  restore_restrict _ ((diagonalConstraints_iff_rowConstraints hq _).mpr
    (normalisedSquare_rowConstraints hN a))

theorem tendsto_pattern_leftRow {k q : ℕ} (hq : 0 < q)
    (a : ∀ N : ℕ, IPattern N k q) {x : FreeIndex k q → ℝ}
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) atTop (𝓝 x))
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Tendsto (fun N : ℕ => ((a N).val.left.row r hr i : ℝ) / N) atTop
      (𝓝 (leftRow (restore x) r hr i)) := by
  have h := ((continuous_leftRow_entry (k := k) (q := q) r hr i).tendsto x).comp ha
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  change leftRow (restore (restrict (normalisedSquare (a N).val))) r hr i = _
  rw [restore_normalisedSquare (by omega) hq, leftRow_normalisedSquare]

theorem tendsto_pattern_rightRow {k q : ℕ} (hq : 0 < q)
    (a : ∀ N : ℕ, IPattern N k q) {x : FreeIndex k q → ℝ}
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) atTop (𝓝 x))
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Tendsto (fun N : ℕ => ((a N).val.right.row r hr i : ℝ) / N) atTop
      (𝓝 (rightRow (restore x) r hr i)) := by
  have h := ((continuous_rightRow_entry (k := k) (q := q) r hr i).tendsto x).comp ha
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  change rightRow (restore (restrict (normalisedSquare (a N).val))) r hr i = _
  rw [restore_normalisedSquare (by omega) hq, rightRow_normalisedSquare]

theorem tendsto_scaled_edgeExtension {r : ℕ} (y : ℕ → Fin r → ℕ) (z : Fin r → ℝ)
    (hy : ∀ i, Tendsto (fun N : ℕ => (y N i : ℝ) / N) atTop (𝓝 (z i)))
    (i : Fin (r + 2)) :
    Tendsto (fun N : ℕ => (CBetaE.edgeExtension N (y N) i : ℝ) / N) atTop
      (𝓝 (edgeExtension z i)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [CBetaE.edgeExtension, edgeExtension, Fin.cons_zero]
    simpa only [add_zero] using tendsto_natCast_div_add_atTop (0 : ℝ)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [CBetaE.edgeExtension, edgeExtension, Fin.cons_succ, Fin.snoc_last,
        Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · simpa only [CBetaE.edgeExtension, edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]
        using hy j

end CBetaE.Continuous

end
