/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriCoherence

/-! # Source branching coefficients and predecessor indices on every pair

The branching coefficient is the original product on interlacing pairs and
zero elsewhere. Predecessors are defined on their actual signature and
interlacing domain, without requiring the current lower row to interlace.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The source branching coefficient extended by zero outside its support. -/
noncomputable def branchingCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) : ℝ :=
  if Interlaces mu.val top.val then branchingProduct delta mu.val top.val else 0

theorem branchingCoefficient_of_interlaces {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    branchingCoefficient delta mu top = branchingProduct delta mu.val top.val := by
  simp only [branchingCoefficient, hi, ite_true]

theorem branchingCoefficient_of_not_interlaces {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : ¬ Interlaces mu.val top.val) :
    branchingCoefficient delta mu top = 0 := by
  simp only [branchingCoefficient, hi, ite_false]

/-- All one-box predecessors that are signatures and interlace the fixed top. -/
def LowerPredecessorIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :=
  {k : Fin n // 0 < mu.val k ∧
    Antitone (fun j => mu.val j - if j = k then 1 else 0) ∧
    Interlaces (fun j => mu.val j - if j = k then 1 else 0) top.val}

namespace LowerPredecessorIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Finite (LowerPredecessorIndex mu top) := by
  unfold LowerPredecessorIndex
  infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Fintype (LowerPredecessorIndex mu top) := Fintype.ofFinite _

def previous {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerPredecessorIndex mu top) : Signature n :=
  ⟨fun j => mu.val j - if j = k.val then 1 else 0, k.property.2.1⟩

@[simp]
theorem previous_val {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerPredecessorIndex mu top) (j : Fin n) :
    k.previous.val j = mu.val j - if j = k.val then 1 else 0 := rfl

theorem interlaces {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerPredecessorIndex mu top) : Interlaces k.previous.val top.val := k.property.2.2

theorem canRaise {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerPredecessorIndex mu top) : k.previous.CanRaise k.val := by
  intro j hj
  have hpart := mu.property hj.le
  have hk := k.property.1
  simp only [previous_val, ne_of_lt hj, ite_true, ite_false, Nat.sub_zero]
  omega

theorem raise_previous {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerPredecessorIndex mu top) : k.previous.raise k.val k.canRaise = mu := by
  apply Subtype.ext
  funext j
  by_cases hj : j = k.val
  · subst j
    have hk := k.property.1
    simp only [Signature.raise_val, previous_val, ite_true]
    omega
  · simp only [Signature.raise_val, previous_val, hj, ite_false, Nat.sub_zero, Nat.add_zero]

end LowerPredecessorIndex

/-- On an interlacing base pair the general predecessor domain is exactly the
strict-gap domain already used in the checked source coherence theorem. -/
def lowerPredecessorIndexEquiv {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hi : Interlaces mu.val top.val) : LowerPredecessorIndex mu top ≃ LowerRemoveIndex mu top where
  toFun k := ⟨k.val, by
    have h := (k.interlaces k.val).1
    have hp := k.property.1
    simp only [LowerPredecessorIndex.previous_val, ite_true] at h
    omega⟩
  invFun k := ⟨k.val, by
    have hk := k.property
    exact ⟨by omega, (k.lowered hi).property, k.interlaces hi⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem source_lower_pieri_sum_general_of_interlaces {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (∑ k : LowerPredecessorIndex mu top, oneBoxHookProduct delta k.previous k.val *
      branchingProduct delta k.previous.val top.val) =
      ∑ k : LowerRemoveIndex mu top, oneBoxHookProduct delta (k.lowered hi) k.val *
        branchingProduct delta (k.lowered hi).val top.val := by
  apply Fintype.sum_equiv (lowerPredecessorIndexEquiv mu top hi)
  intro k
  rfl

end CBetaE

end
