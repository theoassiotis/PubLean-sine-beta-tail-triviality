/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripCoherence

/-! # Lower strip predecessors without a base-support hypothesis

The genuine predecessor domain includes positivity, signature order and
interlacing of the decreased row. On interlacing base pairs it agrees
exactly with the strict-gap domain in the proved strip coherence theorem.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

def LowerPredecessorStripIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :=
  {s : Finset (Fin n) // s.card = r ∧ (∀ k ∈ s, 0 < mu.val k) ∧
    Antitone (fun k => mu.val k - if k ∈ s then 1 else 0) ∧
    Interlaces (fun k => mu.val k - if k ∈ s then 1 else 0) top.val}

namespace LowerPredecessorStripIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Finite (LowerPredecessorStripIndex mu top r) := by unfold LowerPredecessorStripIndex; infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Fintype (LowerPredecessorStripIndex mu top r) := Fintype.ofFinite _

def previous {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) : Signature n :=
  ⟨fun k => mu.val k - if k ∈ s.val then 1 else 0, s.property.2.2.1⟩

@[simp]
theorem previous_val {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) (k : Fin n) :
    s.previous.val k = mu.val k - if k ∈ s.val then 1 else 0 := rfl

theorem interlaces {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) : Interlaces s.previous.val top.val := s.property.2.2.2

theorem previous_add_indicator {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) (k : Fin n) :
    s.previous.val k + (if k ∈ s.val then 1 else 0) = mu.val k := by
  by_cases hk : k ∈ s.val
  · have hp := s.property.2.1 k hk
    simp only [previous_val, hk, ite_true]
    omega
  · simp only [previous_val, hk, ite_false, Nat.sub_zero, Nat.add_zero]

theorem canRaiseSet {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) : s.previous.CanRaiseSet s.val := by
  intro a b hab
  simp only [previous_add_indicator]
  exact mu.property hab

theorem raiseSet_previous {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) : s.previous.raiseSet s.val s.canRaiseSet = mu := by
  apply Subtype.ext
  funext k
  exact s.previous_add_indicator k

end LowerPredecessorStripIndex

def lowerPredecessorStripEquiv {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hi : Interlaces mu.val top.val) (r : ℕ) :
    LowerPredecessorStripIndex mu top r ≃ LowerStripIndex mu top r where
  toFun s := ⟨s.val, s.property.1, by
    intro k hk
    have h := (s.interlaces k).1
    simp only [LowerPredecessorStripIndex.previous_val, hk, ite_true] at h
    have hp := s.property.2.1 k hk
    omega⟩
  invFun s := ⟨s.val, s.property.1, (by intro k hk; have h := s.property.2 k hk; omega),
    (s.previous hi).property, s.interlaces hi⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem source_lower_strip_sum_general_of_interlaces {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    (∑ s : LowerPredecessorStripIndex mu top r,
      stripHookProduct delta s.previous s.val * branchingProduct delta s.previous.val top.val) =
    ∑ s : LowerStripIndex mu top r,
      stripHookProduct delta (s.previous hi) s.val * branchingProduct delta (s.previous hi).val top.val := by
  exact (lowerPredecessorStripEquiv mu top hi r).sum_comp
    (fun s => stripHookProduct delta (s.previous hi) s.val * branchingProduct delta (s.previous hi).val top.val)

theorem strip_branching_compatibility_of_interlaces {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  rw [source_lower_strip_sum_general_of_interlaces delta mu top hi,
    source_lower_strip_sum_general_of_interlaces delta mu top hi]
  exact source_strip_coherence hd mu top hi r

end CBetaE

end
