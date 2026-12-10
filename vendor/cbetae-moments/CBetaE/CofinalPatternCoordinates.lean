/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternCoordinateLimits

/-! # Source-coordinate limits along arbitrary cofinal denominators -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE.Continuous

theorem tendsto_pattern_leftRow_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {k q : ℕ} (hq : 0 < q)
    (a : ∀ N : α, IPattern (den N) k q) {x : FreeIndex k q → ℝ}
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) l (𝓝 x))
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Tendsto (fun N : α => ((a N).val.left.row r hr i : ℝ) / den N) l
      (𝓝 (leftRow (restore x) r hr i)) := by
  have h := ((continuous_leftRow_entry (k := k) (q := q) r hr i).tendsto x).comp ha
  apply h.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with N hN
  change leftRow (restore (restrict (normalisedSquare (a N).val))) r hr i = _
  rw [restore_normalisedSquare (by omega) hq, leftRow_normalisedSquare]

theorem tendsto_pattern_rightRow_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {k q : ℕ} (hq : 0 < q)
    (a : ∀ N : α, IPattern (den N) k q) {x : FreeIndex k q → ℝ}
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) l (𝓝 x))
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    Tendsto (fun N : α => ((a N).val.right.row r hr i : ℝ) / den N) l
      (𝓝 (rightRow (restore x) r hr i)) := by
  have h := ((continuous_rightRow_entry (k := k) (q := q) r hr i).tendsto x).comp ha
  apply h.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with N hN
  change rightRow (restore (restrict (normalisedSquare (a N).val))) r hr i = _
  rw [restore_normalisedSquare (by omega) hq, rightRow_normalisedSquare]

theorem tendsto_scaled_edgeExtension_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {r : ℕ} (y : α → Fin r → ℕ) (z : Fin r → ℝ)
    (hy : ∀ i, Tendsto (fun N : α => (y N i : ℝ) / den N) l (𝓝 (z i)))
    (i : Fin (r + 2)) :
    Tendsto (fun N : α => (CBetaE.edgeExtension (den N) (y N) i : ℝ) / den N) l
      (𝓝 (edgeExtension z i)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [CBetaE.edgeExtension, edgeExtension, Fin.cons_zero]
    simpa only [add_zero, Function.comp_def] using (tendsto_natCast_div_add_atTop (0 : ℝ)).comp hD
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [CBetaE.edgeExtension, edgeExtension, Fin.cons_succ, Fin.snoc_last,
        Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · simpa only [CBetaE.edgeExtension, edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]
        using hy j


end CBetaE.Continuous

end
