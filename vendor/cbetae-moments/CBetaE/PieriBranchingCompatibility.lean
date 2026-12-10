/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriOffSupportIndices

/-! # Full one-box branching compatibility on all source pairs

The off-support sums are paired at upper walls, and the interlacing case is
the already checked all-parameter source coherence. The final theorem has no
interlacing or genericity hypothesis on the source pair.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem source_offSupport_pieri_sum_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val) :
    (∑ a : TopRaiseIndex mu top, oneBoxHookProduct delta top a.val *
      branchingProduct delta mu.val a.raised.val) =
      ∑ b : LowerPredecessorIndex mu top, oneBoxHookProduct delta b.previous b.val *
        branchingProduct delta b.previous.val top.val := by
  apply Finset.sum_bij (fun a _ => offSupportPredecessor mu top hnot a)
  · intro a _
    exact Finset.mem_univ _
  · intro a _ b _ heq
    apply Subtype.ext
    exact (offSupportPredecessor_cast mu top hnot a).trans
      ((congrArg (fun p : LowerPredecessorIndex mu top => p.val.castSucc) heq).trans
        (offSupportPredecessor_cast mu top hnot b).symm)
  · intro b _
    let a := offSupportTopIncrement mu top hnot b
    refine ⟨a, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    have hcast := (offSupportPredecessor_cast mu top hnot a).symm.trans
      (offSupportTopIncrement_val mu top hnot b)
    exact congrArg (fun i : Fin (n + 1) => i.val) hcast
  · intro a _
    let b := offSupportPredecessor mu top hnot a
    have hc : a.val = b.val.castSucc := offSupportPredecessor_cast mu top hnot a
    have ht : top.CanRaise b.val.castSucc := by
      rw [← hc]
      exact a.property.1
    have hw := offSupport_lower_wall mu top hnot b
    have h := source_pieri_wall_coefficient hd b.previous top b.interlaces b.val b.canRaise ht hw
    rw [b.raise_previous] at h
    have hraised : top.raise b.val.castSucc ht = a.raised := by
      change top.raise b.val.castSucc ht = top.raise a.val a.property.1
      apply Subtype.ext
      funext i
      simp only [Signature.raise_val, hc]
    rw [hraised] at h
    simpa only [← hc] using h

/-- Full one-box branching compatibility for the source coefficients.
Every pair of nonnegative signatures is included, with the original source
coefficient equal to zero when the base pair does not interlace. -/
theorem oneBox_branching_compatibility {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) :
    (∑ a : TopRaiseIndex mu top, oneBoxHookProduct delta top a.val *
      branchingProduct delta mu.val a.raised.val) =
      branchingCoefficient delta mu top +
        ∑ b : LowerPredecessorIndex mu top, oneBoxHookProduct delta b.previous b.val *
          branchingProduct delta b.previous.val top.val := by
  by_cases hi : Interlaces mu.val top.val
  · rw [branchingCoefficient_of_interlaces delta mu top hi,
      source_lower_pieri_sum_general_of_interlaces delta mu top hi]
    exact source_oneBox_coherence hd mu top hi
  · rw [branchingCoefficient_of_not_interlaces delta mu top hi, zero_add]
    exact source_offSupport_pieri_sum_identity hd mu top hi

end CBetaE

end
