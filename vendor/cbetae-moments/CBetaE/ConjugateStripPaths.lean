/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ConjugatePieriBranching
public import CBetaE.BoundedJackSignatures
public import CBetaE.StripPieriIndices

/-! # Exact reindexing of bounded vertical strips and conjugate branching paths -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

theorem conjugateIn_inj {n m : ℕ} (a b : Signature n)
    (ha : ∀ i, a.val i ≤ m) (hb : ∀ i, b.val i ≤ m)
    (h : a.conjugateIn m ha = b.conjugateIn m hb) : a = b := by
  have hd := congrArg Signature.diagram h
  rw [diagram_conjugateIn, diagram_conjugateIn] at hd
  have ht := congrArg YoungDiagram.transpose hd
  rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose] at ht
  exact diagram_injective n ht

theorem row_bounds_of_conjugate_interlaces {n m : ℕ} (a b : Signature n)
    (ha : ∀ i, a.val i ≤ m) (hb : ∀ i, b.val i ≤ m + 1)
    (hi : Interlaces (a.conjugateIn m ha).val (b.conjugateIn (m + 1) hb).val) (p : Fin n) :
    a.val p ≤ b.val p ∧ b.val p ≤ a.val p + 1 := by
  constructor
  · by_contra hn
    have hp : b.val p < a.val p := lt_of_not_ge hn
    let j : Fin m := ⟨b.val p, lt_of_lt_of_le hp (ha p)⟩
    have hc := (hi j).2
    change a.diagram.colLen (b.val p) ≤ b.diagram.colLen (b.val p) at hc
    have hleft := (a.lt_colLen_iff p (b.val p)).mpr hp
    have hright := (b.lt_colLen_iff p (b.val p)).mp (lt_of_lt_of_le hleft hc)
    exact (lt_irrefl _) hright
  · by_contra hn
    have hp : a.val p + 1 < b.val p := lt_of_not_ge hn
    let j : Fin m := ⟨a.val p, by have := hb p; omega⟩
    have hc := (hi j).1
    change b.diagram.colLen (a.val p + 1) ≤ a.diagram.colLen (a.val p) at hc
    have hleft := (b.lt_colLen_iff p (a.val p + 1)).mpr hp
    have hright := (a.lt_colLen_iff p (a.val p)).mp (lt_of_lt_of_le hleft hc)
    exact (lt_irrefl _) hright

/-- All valid vertical strips, without fixing their size. -/
def AllStrips {n : ℕ} (top : Signature n) := {s : Finset (Fin n) // top.CanRaiseSet s}

instance {n : ℕ} (top : Signature n) : Finite top.AllStrips := by
  unfold AllStrips
  infer_instance

noncomputable instance {n : ℕ} (top : Signature n) : Fintype top.AllStrips :=
  Fintype.ofFinite _

namespace AllStrips

def raised {n : ℕ} {top : Signature n} (s : top.AllStrips) : Signature n := top.raiseSet s.val s.property

theorem raised_injective {n : ℕ} (top : Signature n) : Function.Injective (raised (top := top)) := by
  intro s t h
  apply Subtype.ext
  ext i
  have hi := congrFun (congrArg Subtype.val h) i
  change top.val i + (if i ∈ s.val then 1 else 0) = top.val i + (if i ∈ t.val then 1 else 0) at hi
  by_cases hs : i ∈ s.val <;> by_cases ht : i ∈ t.val <;> simp_all

end AllStrips

def stripOfRowBounds {n : ℕ} (a b : Signature n)
    (h : ∀ i, a.val i ≤ b.val i ∧ b.val i ≤ a.val i + 1) : a.AllStrips := by
  let s := univ.filter (fun i => a.val i < b.val i)
  have he (i : Fin n) : a.val i + (if i ∈ s then 1 else 0) = b.val i := by
    have := h i
    by_cases hi : a.val i < b.val i <;> simp only [s, mem_filter, mem_univ, true_and, hi, ite_true, ite_false] <;> omega
  exact ⟨s, fun i j hij => by simpa only [he] using b.property hij⟩

@[simp] theorem raised_stripOfRowBounds {n : ℕ} (a b : Signature n)
    (h : ∀ i, a.val i ≤ b.val i ∧ b.val i ≤ a.val i + 1) : (a.stripOfRowBounds b h).raised = b := by
  apply Subtype.ext
  funext i
  change a.val i + (if i ∈ univ.filter (fun j => a.val j < b.val j) then 1 else 0) = b.val i
  have := h i
  by_cases hi : a.val i < b.val i <;> simp only [mem_filter, mem_univ, true_and, hi, ite_true, ite_false] <;> omega

end Signature

abbrev BoundedStripPath (n m : ℕ) := Σ mu : BoundedSignature n m, mu.val.AllStrips

abbrev ConjugateBranchPath (n m : ℕ) :=
  Σ lam : BoundedSignature n (m + 1), LowerSignature (lam.val.conjugateIn (m + 1) lam.property)

def stripPathToBranchPath {n m : ℕ} (p : BoundedStripPath n m) : ConjugateBranchPath n m :=
  ⟨⟨p.2.raised, p.1.val.raiseSet_width p.2.val p.2.property p.1.property⟩,
    ⟨p.1.val.conjugateIn m p.1.property,
      p.1.val.interlaces_conjugate_raiseSet p.2.val p.2.property p.1.property⟩⟩

theorem conjugateBranchPath_ext {n m : ℕ} (p q : ConjugateBranchPath n m)
    (ht : p.1 = q.1) (hl : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨p, a⟩
  rcases q with ⟨q, b⟩
  dsimp only at ht hl
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext hl)

theorem stripPathToBranchPath_injective (n m : ℕ) :
    Function.Injective (stripPathToBranchPath (n := n) (m := m)) := by
  intro p q h
  have hl := congrArg (fun x : ConjugateBranchPath n m => x.2.val) h
  have ht := congrArg (fun x : ConjugateBranchPath n m => x.1.val) h
  have hmu : p.1 = q.1 := Subtype.ext
    (Signature.conjugateIn_inj p.1.val q.1.val p.1.property q.1.property hl)
  rcases p with ⟨p, a⟩
  rcases q with ⟨q, b⟩
  dsimp only at hmu
  subst q
  exact congrArg (Sigma.mk p) (Signature.AllStrips.raised_injective p.val ht)

def branchPathLower {n m : ℕ} (p : ConjugateBranchPath n m) : BoundedSignature m n :=
  ⟨p.2.val, fun i => (p.2.property i).2.trans (p.1.val.conjugateIn_le (m + 1) p.1.property i.castSucc)⟩

def branchPathSource {n m : ℕ} (p : ConjugateBranchPath n m) : BoundedSignature n m :=
  BoundedSignature.conjugateEquiv m n (branchPathLower p)

theorem branchPathSource_conjugate {n m : ℕ} (p : ConjugateBranchPath n m) :
    (branchPathSource p).val.conjugateIn m (branchPathSource p).property = p.2.val :=
  p.2.val.conjugateIn_conjugateIn n (branchPathLower p).property

theorem stripPathToBranchPath_surjective (n m : ℕ) :
    Function.Surjective (stripPathToBranchPath (n := n) (m := m)) := by
  intro p
  let mu := branchPathSource p
  have hi : Interlaces (mu.val.conjugateIn m mu.property).val
      (p.1.val.conjugateIn (m + 1) p.1.property).val := by
    rw [branchPathSource_conjugate]
    exact p.2.property
  let s := mu.val.stripOfRowBounds p.1.val
    (mu.val.row_bounds_of_conjugate_interlaces p.1.val mu.property p.1.property hi)
  refine ⟨⟨mu, s⟩, conjugateBranchPath_ext _ p ?_ ?_⟩
  · apply Subtype.ext
    exact Signature.raised_stripOfRowBounds mu.val p.1.val
      (mu.val.row_bounds_of_conjugate_interlaces p.1.val mu.property p.1.property hi)
  · exact branchPathSource_conjugate p

noncomputable def conjugateStripPathEquiv (n m : ℕ) : BoundedStripPath n m ≃ ConjugateBranchPath n m :=
  Equiv.ofBijective stripPathToBranchPath
    ⟨stripPathToBranchPath_injective n m, stripPathToBranchPath_surjective n m⟩

end CBetaE

end
