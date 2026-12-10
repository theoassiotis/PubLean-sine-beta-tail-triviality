/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopStripBoundary

/-! # Actual lower-strip predecessors on an interlacing base pair -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

def LowerStripIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :=
  {s : Finset (Fin n) // s.card = r ∧ ∀ k ∈ s, top.val k.succ < mu.val k}

namespace LowerStripIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Finite (LowerStripIndex mu top r) := by unfold LowerStripIndex; infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Fintype (LowerStripIndex mu top r) := Fintype.ofFinite _

def previous {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) : Signature n :=
  ⟨fun k => mu.val k - if k ∈ s.val then 1 else 0, by
    intro a b hab
    by_cases ha : a ∈ s.val
    · by_cases hb : b ∈ s.val
      · simp only [ha, hb, ite_true]
        exact Nat.sub_le_sub_right (mu.property hab) _
      · have hlt : a < b := lt_of_le_of_ne hab (by intro h; subst b; exact hb ha)
        have hidx : a.succ ≤ b.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt (show a.val < b.val from hlt)
        have hpart := (hi b).2.trans (top.property hidx)
        have hg := s.property.2 a ha
        simp only [ha, hb, ite_true, ite_false, Nat.sub_zero]
        omega
    · simp only [ha, ite_false, Nat.sub_zero]
      exact (Nat.sub_le _ _).trans (mu.property hab)⟩

@[simp]
theorem previous_val {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) (k : Fin n) :
    (s.previous hi).val k = mu.val k - if k ∈ s.val then 1 else 0 := rfl

theorem interlaces {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) :
    Interlaces (s.previous hi).val top.val := by
  intro k
  constructor
  · by_cases hk : k ∈ s.val
    · have hg := s.property.2 k hk
      simp only [previous_val, hk, ite_true]
      omega
    · simpa only [previous_val, hk, ite_false, Nat.sub_zero] using (hi k).1
  · exact (Nat.sub_le _ _).trans (hi k).2

theorem previous_add_indicator {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) (k : Fin n) :
    (s.previous hi).val k + (if k ∈ s.val then 1 else 0) = mu.val k := by
  by_cases hk : k ∈ s.val
  · have hg := s.property.2 k hk
    simp only [previous_val, hk, ite_true]
    omega
  · simp only [previous_val, hk, ite_false, Nat.sub_zero, Nat.add_zero]

theorem canRaiseSet {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) :
    (s.previous hi).CanRaiseSet s.val := by
  intro a b hab
  simp only [previous_add_indicator]
  exact mu.property hab

theorem raiseSet_previous {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) :
    (s.previous hi).raiseSet s.val (s.canRaiseSet hi) = mu := by
  apply Subtype.ext
  funext k
  exact s.previous_add_indicator hi k

theorem rowSum_previous {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerStripIndex mu top r) (hi : Interlaces mu.val top.val) :
    rowSum (s.previous hi).val + r = rowSum mu.val := by
  have h := Signature.rowSum_raiseSet (s.previous hi) s.val (s.canRaiseSet hi)
  rw [s.raiseSet_previous hi, s.property.1] at h
  exact h.symm

end LowerStripIndex

end CBetaE

end
