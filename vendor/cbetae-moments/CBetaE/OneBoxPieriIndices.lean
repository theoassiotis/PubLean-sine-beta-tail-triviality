/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriBranchingCompatibility
public import CBetaE.FixedTopBranching

/-! # Finite edge sets for polynomial one-box Pieri -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace Signature

/-- All addable indices of a source signature. -/
def RaiseIndex {n : ℕ} (top : Signature n) := {k : Fin n // top.CanRaise k}

namespace RaiseIndex

instance {n : ℕ} (top : Signature n) : Finite (top.RaiseIndex) := by
  unfold RaiseIndex
  infer_instance

noncomputable instance {n : ℕ} (top : Signature n) : Fintype (top.RaiseIndex) := Fintype.ofFinite _

def raised {n : ℕ} {top : Signature n} (k : top.RaiseIndex) : Signature n :=
  top.raise k.val k.property

theorem heq_of_val {n : ℕ} {a b : Signature n} (i : a.RaiseIndex) (j : b.RaiseIndex)
    (hab : a = b) (hij : i.val = j.val) : HEq i j := by
  subst b
  exact heq_of_eq (Subtype.ext hij)

end RaiseIndex

@[simp]
theorem raise_sub_indicator {n : ℕ} (top : Signature n) (k : Fin n) (hk : top.CanRaise k)
    (j : Fin n) :
    (top.raise k hk).val j - (if j = k then 1 else 0) = top.val j := by
  rw [raise_val]
  exact Nat.add_sub_cancel _ _

end Signature

/-- Raise the top, then branch. -/
abbrev OneBoxUpperEdge {n : ℕ} (top : Signature (n + 1)) :=
  Σ k : top.RaiseIndex, LowerSignature k.raised

/-- Branch, then raise the lower row. -/
abbrev OneBoxLowerEdge {n : ℕ} (top : Signature (n + 1)) :=
  Σ mu : LowerSignature top, mu.val.RaiseIndex

def OneBoxUpperEdge.target {n : ℕ} {top : Signature (n + 1)} (e : OneBoxUpperEdge top) :
    Signature n := e.2.val

def OneBoxLowerEdge.target {n : ℕ} {top : Signature (n + 1)} (e : OneBoxLowerEdge top) :
    Signature n := e.2.raised

/-- A top-raise branching fibre is exactly the valid top-increment set. -/
def oneBoxUpperFiberEquiv {n : ℕ} (top : Signature (n + 1)) (mu : Signature n) :
    {e : OneBoxUpperEdge top // e.target = mu} ≃ TopRaiseIndex mu top where
  toFun e := ⟨e.val.1.val, e.val.1.property, by
    have h := e.val.2.property
    change Interlaces e.val.2.val.val _ at h
    rw [show e.val.2.val = mu from e.property] at h
    exact h⟩
  invFun k := ⟨⟨⟨k.val, k.property.1⟩, ⟨mu, k.interlaces⟩⟩, rfl⟩
  left_inv e := by
    rcases e with ⟨⟨k, row⟩, he⟩
    change row.val = mu at he
    subst mu
    rfl
  right_inv _ := rfl

/-- The actual predecessor corresponding to a raised lower row. -/
def predecessorIndexOfRaise {n : ℕ} (top : Signature (n + 1)) (mu : LowerSignature top)
    (k : mu.val.RaiseIndex) : LowerPredecessorIndex k.raised top :=
  ⟨k.val, by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Signature.RaiseIndex.raised, Signature.raise_val, ite_true]
      omega
    · simpa only [Signature.RaiseIndex.raised, Signature.raise_sub_indicator] using mu.val.property
    · simpa only [Signature.RaiseIndex.raised, Signature.raise_sub_indicator] using mu.property⟩

theorem previous_predecessorIndexOfRaise {n : ℕ} (top : Signature (n + 1))
    (mu : LowerSignature top) (k : mu.val.RaiseIndex) :
    (predecessorIndexOfRaise top mu k).previous = mu.val := by
  apply Subtype.ext
  funext j
  exact Signature.raise_sub_indicator mu.val k.val k.property j

/-- A branch-then-raise fibre contains exactly all valid predecessors of the target. -/
def oneBoxLowerFiberEquiv {n : ℕ} (top : Signature (n + 1)) (mu : Signature n) :
    {e : OneBoxLowerEdge top // e.target = mu} ≃ LowerPredecessorIndex mu top where
  toFun e := by
    rcases e with ⟨⟨row, k⟩, he⟩
    change k.raised = mu at he
    refine ⟨k.val, ?_⟩
    rw [← he]
    exact (predecessorIndexOfRaise top row k).property
  invFun k := ⟨⟨⟨k.previous, k.interlaces⟩, ⟨k.val, k.canRaise⟩⟩, k.raise_previous⟩
  left_inv e := by
    rcases e with ⟨⟨row, k⟩, he⟩
    change k.raised = mu at he
    subst mu
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext (previous_predecessorIndexOfRaise top row k)
    · exact Signature.RaiseIndex.heq_of_val _ _ (previous_predecessorIndexOfRaise top row k) rfl
  right_inv k := by
    apply Subtype.ext
    rfl

/-- A finite common target set for the three branching paths. -/
noncomputable def oneBoxLowerSupport {n : ℕ} (top : Signature (n + 1)) : Finset (Signature n) :=
  (Finset.univ.image (OneBoxUpperEdge.target (top := top))) ∪
    (Finset.univ.image (OneBoxLowerEdge.target (top := top))) ∪
      (Finset.univ.image (fun mu : LowerSignature top => mu.val))

end CBetaE

end
