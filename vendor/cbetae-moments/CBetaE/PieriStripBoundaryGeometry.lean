/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripPredecessors

/-! # The exact support geometry outside the base branching domain

Only upper deficits of exactly one can contribute. Such deficits force
specific coordinates in every supported top strip and lower predecessor.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem isEmpty_topStrip_of_lower_violation {n r : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : mu.val j < top.val j.succ) : IsEmpty (TopStripIndex mu top r) := by
  refine ⟨fun s => ?_⟩
  have h := (s.interlaces j).1
  simp only [TopStripIndex.raised, Signature.raiseSet_val] at h
  split_ifs at h <;> omega

theorem isEmpty_lowerPredecessorStrip_of_lower_violation {n r : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : mu.val j < top.val j.succ) : IsEmpty (LowerPredecessorStripIndex mu top r) := by
  refine ⟨fun s => ?_⟩
  have h := (s.interlaces j).1
  simp only [LowerPredecessorStripIndex.previous_val] at h
  split_ifs at h <;> omega

theorem isEmpty_topStrip_of_upper_gap {n r : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : top.val j.castSucc + 1 < mu.val j) : IsEmpty (TopStripIndex mu top r) := by
  refine ⟨fun s => ?_⟩
  have h := (s.interlaces j).2
  simp only [TopStripIndex.raised, Signature.raiseSet_val] at h
  split_ifs at h <;> omega

theorem isEmpty_lowerPredecessorStrip_of_upper_gap {n r : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : top.val j.castSucc + 1 < mu.val j) : IsEmpty (LowerPredecessorStripIndex mu top r) := by
  refine ⟨fun s => ?_⟩
  have h := (s.interlaces j).2
  have hrec := s.previous_add_indicator j
  split_ifs at hrec <;> omega

theorem topStrip_forced_at_upper_wall {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : TopStripIndex mu top r) (j : Fin n) (hj : top.val j.castSucc < mu.val j) :
    j.castSucc ∈ s.val ∧ mu.val j = top.val j.castSucc + 1 := by
  have h := (s.interlaces j).2
  simp only [TopStripIndex.raised, Signature.raiseSet_val] at h
  by_cases hk : j.castSucc ∈ s.val
  · simp only [hk, ite_true] at h
    exact ⟨hk, by omega⟩
  · simp only [hk, ite_false, Nat.add_zero] at h
    omega

theorem predecessorStrip_forced_at_upper_wall {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) (j : Fin n) (hj : top.val j.castSucc < mu.val j) :
    j ∈ s.val ∧ s.previous.val j = top.val j.castSucc ∧ mu.val j = top.val j.castSucc + 1 := by
  have h := (s.interlaces j).2
  have hrec := s.previous_add_indicator j
  by_cases hk : j ∈ s.val
  · simp only [hk, ite_true] at hrec
    exact ⟨hk, by omega, by omega⟩
  · simp only [hk, ite_false, Nat.add_zero] at hrec
    omega

theorem strip_branching_compatibility_of_lower_violation {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : mu.val j < top.val j.succ) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  have : IsEmpty (TopStripIndex mu top (r + 1)) := isEmpty_topStrip_of_lower_violation mu top j hj
  have : IsEmpty (LowerPredecessorStripIndex mu top (r + 1)) :=
    isEmpty_lowerPredecessorStrip_of_lower_violation mu top j hj
  have : IsEmpty (LowerPredecessorStripIndex mu top r) :=
    isEmpty_lowerPredecessorStrip_of_lower_violation mu top j hj
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

theorem strip_branching_compatibility_of_upper_gap {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (j : Fin n)
    (hj : top.val j.castSucc + 1 < mu.val j) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  have : IsEmpty (TopStripIndex mu top (r + 1)) := isEmpty_topStrip_of_upper_gap mu top j hj
  have : IsEmpty (LowerPredecessorStripIndex mu top (r + 1)) :=
    isEmpty_lowerPredecessorStrip_of_upper_gap mu top j hj
  have : IsEmpty (LowerPredecessorStripIndex mu top r) :=
    isEmpty_lowerPredecessorStrip_of_upper_gap mu top j hj
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

end CBetaE

end
