/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TriangularArrayIntegral

/-! # Identifying triangular product densities with the source row products -/

@[expose] public section

open Finset Set
open scoped ENNReal Classical

namespace CBetaE
open CBetaE.Continuous

abbrev BoundedRows (m : ℕ) := (r : ℕ) → r ≤ m → (Fin r → ℝ)

def rowsInterlace {m : ℕ} (rows : BoundedRows m) : Prop :=
  ∀ r : Fin m, rows r.val (by omega) ∈ interlacingBox (rows (r.val + 1) r.isLt)

/-- The recursively grouped weight is precisely the product of all source
edges on the strict triangular domain, extended by zero outside it. -/
theorem triangularArrayWeight_rows (edge : ArrayEdge) (m : ℕ) (rows : BoundedRows m) :
    triangularArrayWeight edge m (rows m le_rfl) (fun p => rows p.1.val (by omega) p.2) =
      if rowsInterlace rows then ∏ r : Fin m, edge r.val (rows r.val (by omega))
        (rows (r.val + 1) r.isLt) else 0 := by
  induction m with
  | zero => simp [triangularArrayWeight, rowsInterlace]
  | succ m ih =>
    let prev : BoundedRows m := fun r hr => rows r (by omega)
    have htop : lowerArrayTop (fun p : LowerArrayIndex (m + 1) => rows p.1.val (by omega) p.2) =
        rows m (by omega) := rfl
    have htail : lowerArrayTail (fun p : LowerArrayIndex (m + 1) => rows p.1.val (by omega) p.2) =
        fun p => prev p.1.val (by omega) p.2 := rfl
    have hsplit : rowsInterlace rows ↔ rowsInterlace prev ∧
        rows m (by omega) ∈ interlacingBox (rows (m + 1) le_rfl) := by
      unfold rowsInterlace
      rw [Fin.forall_iff_castSucc]
      exact and_comm
    rw [triangularArrayWeight, htop, htail, ih prev, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hsplit]
    by_cases hp : rowsInterlace prev <;>
      by_cases ht : rows m (by omega) ∈ interlacingBox (rows (m + 1) le_rfl) <;>
      simp only [hp, ht, ite_true, ite_false, true_and, false_and, zero_mul, prev]

/-- Strict unit bounds on the fixed top row propagate to every lower row. -/
theorem rows_mem_orderedUnitRegion {m : ℕ} {rows : BoundedRows m}
    (ht : rows m le_rfl ∈ orderedUnitRegion m) (hi : rowsInterlace rows) :
    ∀ r (hr : r ≤ m), rows r hr ∈ orderedUnitRegion r := by
  induction m with
  | zero =>
    intro r hr
    have he : r = 0 := by omega
    subst r
    exact ht
  | succ m ih =>
    have hm : rows m (by omega) ∈ orderedUnitRegion m :=
      interlacingBox_mem_orderedUnitRegion ht (hi (Fin.last m))
    intro r hr
    by_cases he : r = m + 1
    · subst r; exact ht
    · exact ih (rows := fun r hr => rows r (by omega)) hm
        (fun i => hi i.castSucc) r (by omega)

end CBetaE

end
