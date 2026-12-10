/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripHookUnion

/-! # Composition of disjoint strip moves -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE.Signature

theorem raiseSet_add_disjoint_indicator {n : ℕ} (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t) (j : Fin n) :
    (top.raiseSet s hs).val j + (if j ∈ t then 1 else 0) =
      top.val j + if j ∈ s ∪ t then 1 else 0 := by
  by_cases hjs : j ∈ s
  · have hjt : j ∉ t := fun h => (Finset.disjoint_left.mp hst) hjs h
    simp only [raiseSet_val, hjs, hjt, ite_true, ite_false, Nat.add_zero,
      Finset.mem_union, true_or]
  · simp only [raiseSet_val, hjs, ite_false, Nat.add_zero, Finset.mem_union, false_or]

theorem canRaiseSet_after_disjoint {n : ℕ} (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t)
    (hu : top.CanRaiseSet (s ∪ t)) : (top.raiseSet s hs).CanRaiseSet t := by
  intro a b hab
  simp only [raiseSet_add_disjoint_indicator top s t hs hst]
  exact hu hab

theorem raiseSet_disjoint_union {n : ℕ} (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t)
    (hu : top.CanRaiseSet (s ∪ t)) :
    (top.raiseSet s hs).raiseSet t (top.canRaiseSet_after_disjoint s t hs hst hu) =
      top.raiseSet (s ∪ t) hu := by
  apply Subtype.ext
  funext j
  exact top.raiseSet_add_disjoint_indicator s t hs hst j

theorem canRaiseSet_union_of_after {n : ℕ} (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t)
    (ht : (top.raiseSet s hs).CanRaiseSet t) : top.CanRaiseSet (s ∪ t) := by
  intro a b hab
  have h := ht hab
  simpa only [raiseSet_add_disjoint_indicator top s t hs hst] using h

end CBetaE.Signature

end
