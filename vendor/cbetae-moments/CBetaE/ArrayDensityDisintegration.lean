/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TriangularArrayRows
public import CBetaE.CoefficientMeasure

/-! # The exact source density split into its two triangular factors -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE.Continuous

def sourceLeftRows {m : ℕ} (y : SquareIndex m → ℝ) : BoundedRows m :=
  fun r hr => leftRow y r hr

def sourceRightRows {m : ℕ} (y : SquareIndex m → ℝ) : BoundedRows m :=
  fun r hr => rightRow y r hr

theorem strictRegion_iff_middle {k q : ℕ} (x : FreeIndex k q → ℝ) :
    x ∈ strictRegion k q ↔
      leftRow (restore x) (k * q) le_rfl ∈ orderedUnitRegion (k * q) ∧
      rowsInterlace (sourceLeftRows (restore x)) ∧ rowsInterlace (sourceRightRows (restore x)) := by
  constructor
  · intro hx
    exact ⟨⟨leftRow_strictAnti hx _ le_rfl, fun _ => hx.1 _⟩,
      (fun r => hx.2.1 r.val r.isLt), (fun r => hx.2.2 r.val r.isLt)⟩
  · rintro ⟨ht, hl, hr⟩
    have hL := rows_mem_orderedUnitRegion ht hl
    have htR : rightRow (restore x) (k * q) le_rfl ∈ orderedUnitRegion (k * q) := by
      rw [← middle_row_eq]
      exact ht
    have hR := rows_mem_orderedUnitRegion htR hr
    refine ⟨?_, (fun r h => hl ⟨r, h⟩), (fun r h => hr ⟨r, h⟩)⟩
    intro p
    obtain ⟨s, hs⟩ := splitArrayPosition_surjective (k * q) p
    rw [← hs]
    rcases s with i | (⟨r, i⟩ | ⟨r, i⟩)
    · exact ht.2 i
    · exact (hL r.val (by omega)).2 i
    · exact (hR r.val (by omega)).2 i

                                                                         
                                                                               
theorem source_density_triangular_factors {k q : ℕ} (delta : ℝ) (hd : 0 < delta)
    (x : FreeIndex k q → ℝ) :
    (strictRegion k q).indicator (arrayDensity k q delta hd) x =
      (orderedUnitRegion (k * q)).indicator (fun z =>
        triangularArrayWeight (leftArrayEdge delta hd) (k * q) z
          (fun p => leftRow (restore x) p.1.val (by omega) p.2) *
        triangularArrayWeight (rightArrayEdge delta hd) (k * q) z
          (fun p => rightRow (restore x) p.1.val (by omega) p.2))
        (leftRow (restore x) (k * q) le_rfl) := by
  have hl := triangularArrayWeight_rows (leftArrayEdge delta hd) (k * q) (sourceLeftRows (restore x))
  have hr := triangularArrayWeight_rows (rightArrayEdge delta hd) (k * q) (sourceRightRows (restore x))
  change triangularArrayWeight (rightArrayEdge delta hd) (k * q)
      (rightRow (restore x) (k * q) le_rfl) _ = _ at hr
  rw [← middle_row_eq] at hr
  dsimp only [sourceLeftRows, sourceRightRows] at hl hr
  by_cases ht : leftRow (restore x) (k * q) le_rfl ∈ orderedUnitRegion (k * q)
  · rw [indicator_of_mem ht]
    rw [hl, hr]
    by_cases hL : rowsInterlace (sourceLeftRows (restore x)) <;>
      by_cases hR : rowsInterlace (sourceRightRows (restore x))
    · rw [indicator_of_mem ((strictRegion_iff_middle x).mpr ⟨ht, hL, hR⟩)]
      simp only [ite_eq_left hL, ite_eq_left hR, arrayDensity, leftArrayEdge, rightArrayEdge]
    · rw [indicator_of_notMem (by intro h; exact hR ((strictRegion_iff_middle x).mp h).2.2)]
      simp only [ite_eq_left hL, ite_eq_right hR, mul_zero]
    · rw [indicator_of_notMem (by intro h; exact hL ((strictRegion_iff_middle x).mp h).2.1)]
      simp only [ite_eq_right hL, zero_mul]
    · rw [indicator_of_notMem (by intro h; exact hL ((strictRegion_iff_middle x).mp h).2.1)]
      simp only [ite_eq_right hL, zero_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem (by intro h; exact ht ((strictRegion_iff_middle x).mp h).1)]

end CBetaE.Continuous

end
