/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripBranchingCompatibility
public import CBetaE.FixedTopBranching

/-! # Exact finite strip paths and their branching fibres -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace Signature

def StripIndex {n : ℕ} (top : Signature n) (r : ℕ) :=
  {s : Finset (Fin n) // s.card = r ∧ top.CanRaiseSet s}

namespace StripIndex

instance {n : ℕ} (top : Signature n) (r : ℕ) : Finite (top.StripIndex r) := by
  unfold StripIndex
  infer_instance

noncomputable instance {n : ℕ} (top : Signature n) (r : ℕ) : Fintype (top.StripIndex r) := Fintype.ofFinite _

def raised {n r : ℕ} {top : Signature n} (s : top.StripIndex r) : Signature n :=
  top.raiseSet s.val s.property.2

theorem rowSum_raised {n r : ℕ} {top : Signature n} (s : top.StripIndex r) :
    rowSum s.raised.val = rowSum top.val + r := by
  rw [raised, Signature.rowSum_raiseSet, s.property.1]

theorem heq_of_val {n r : ℕ} {a b : Signature n} (i : a.StripIndex r) (j : b.StripIndex r)
    (hab : a = b) (hij : i.val = j.val) : HEq i j := by
  subst b
  exact heq_of_eq (Subtype.ext hij)

def empty {n : ℕ} (top : Signature n) : top.StripIndex 0 :=
  ⟨∅, rfl, by simpa only [Signature.CanRaiseSet, Finset.notMem_empty, ite_false, Nat.add_zero] using top.property⟩

theorem eq_empty {n : ℕ} {top : Signature n} (s : top.StripIndex 0) : s = empty top :=
  Subtype.ext (Finset.card_eq_zero.mp s.property.1)

@[simp]
theorem raised_empty {n : ℕ} (top : Signature n) : (empty top).raised = top := by
  apply Subtype.ext
  funext j
  simp only [raised, Signature.raiseSet_val, empty, Finset.notMem_empty, ite_false, Nat.add_zero]

end StripIndex

@[simp]
theorem raiseSet_sub_indicator {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (j : Fin n) :
    (top.raiseSet s hs).val j - (if j ∈ s then 1 else 0) = top.val j :=
  Nat.add_sub_cancel _ _

end Signature

abbrev StripUpperEdge {n : ℕ} (top : Signature (n + 1)) (r : ℕ) :=
  Σ s : top.StripIndex r, LowerSignature s.raised

abbrev StripLowerEdge {n : ℕ} (top : Signature (n + 1)) (r : ℕ) :=
  Σ row : LowerSignature top, row.val.StripIndex r

def StripUpperEdge.target {n r : ℕ} {top : Signature (n + 1)} (e : StripUpperEdge top r) : Signature n := e.2.val

def StripLowerEdge.target {n r : ℕ} {top : Signature (n + 1)} (e : StripLowerEdge top r) : Signature n := e.2.raised

def stripUpperFiberEquiv {n : ℕ} (top : Signature (n + 1)) (r : ℕ) (mu : Signature n) :
    {e : StripUpperEdge top r // e.target = mu} ≃ TopStripIndex mu top r where
  toFun e := ⟨e.val.1.val, e.val.1.property.1, e.val.1.property.2, by
    have h := e.val.2.property
    change Interlaces e.val.2.val.val _ at h
    rw [show e.val.2.val = mu from e.property] at h
    exact h⟩
  invFun s := ⟨⟨⟨s.val, s.property.1, s.property.2.1⟩, ⟨mu, s.interlaces⟩⟩, rfl⟩
  left_inv e := by
    rcases e with ⟨⟨s, row⟩, he⟩
    change row.val = mu at he
    subst mu
    rfl
  right_inv _ := rfl

def predecessorStripOfRaise {n r : ℕ} (top : Signature (n + 1)) (row : LowerSignature top)
    (s : row.val.StripIndex r) : LowerPredecessorStripIndex s.raised top r :=
  ⟨s.val, s.property.1, (by
    intro j hj
    simp only [Signature.StripIndex.raised, Signature.raiseSet_val, hj, ite_true]
    omega), (by
    simpa only [Signature.StripIndex.raised, Signature.raiseSet_sub_indicator] using row.val.property), (by
    simpa only [Signature.StripIndex.raised, Signature.raiseSet_sub_indicator] using row.property)⟩

theorem previous_predecessorStripOfRaise {n r : ℕ} (top : Signature (n + 1)) (row : LowerSignature top)
    (s : row.val.StripIndex r) : (predecessorStripOfRaise top row s).previous = row.val := by
  apply Subtype.ext
  funext j
  exact Signature.raiseSet_sub_indicator row.val s.val s.property.2 j

def stripLowerFiberEquiv {n : ℕ} (top : Signature (n + 1)) (r : ℕ) (mu : Signature n) :
    {e : StripLowerEdge top r // e.target = mu} ≃ LowerPredecessorStripIndex mu top r where
  toFun e := by
    rcases e with ⟨⟨row, s⟩, he⟩
    change s.raised = mu at he
    refine ⟨s.val, ?_⟩
    rw [← he]
    exact (predecessorStripOfRaise top row s).property
  invFun s := ⟨⟨⟨s.previous, s.interlaces⟩, ⟨s.val, s.property.1, s.canRaiseSet⟩⟩, s.raiseSet_previous⟩
  left_inv e := by
    rcases e with ⟨⟨row, s⟩, he⟩
    change s.raised = mu at he
    subst mu
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext (previous_predecessorStripOfRaise top row s)
    · exact Signature.StripIndex.heq_of_val _ _ (previous_predecessorStripOfRaise top row s) rfl
  right_inv s := by apply Subtype.ext; rfl

noncomputable def stripLowerSupport {n : ℕ} (top : Signature (n + 1)) (r : ℕ) : Finset (Signature n) :=
  (Finset.univ.image (StripUpperEdge.target (top := top) (r := r + 1))) ∪
    (Finset.univ.image (StripLowerEdge.target (top := top) (r := r + 1))) ∪
      (Finset.univ.image (StripLowerEdge.target (top := top) (r := r)))

end CBetaE

end
