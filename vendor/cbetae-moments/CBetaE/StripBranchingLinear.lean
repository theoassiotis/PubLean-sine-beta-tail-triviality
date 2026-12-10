/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.StripPieriIndices
public import CBetaE.OneBoxBranchingLinear

/-! # Linear extension of the full strip branching recurrence -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem stripUpperFiber_weight {n : ℕ} (delta : ℝ) (top : Signature (n + 1)) (r : ℕ) (mu : Signature n) :
    (∑ e : {e : StripUpperEdge top r // e.target = mu},
      stripHookProduct delta top e.val.1.val * branchingProduct delta e.val.2.val.val e.val.1.raised.val) =
    ∑ s : TopStripIndex mu top r, stripHookProduct delta top s.val * branchingProduct delta mu.val s.raised.val := by
  apply Fintype.sum_equiv (stripUpperFiberEquiv top r mu)
  intro e
  change stripHookProduct delta top e.val.1.val * branchingProduct delta e.val.2.val.val e.val.1.raised.val =
    stripHookProduct delta top e.val.1.val * branchingProduct delta mu.val e.val.1.raised.val
  rw [show e.val.2.val = mu from e.property]

theorem stripLowerFiber_weight {n : ℕ} (delta : ℝ) (top : Signature (n + 1)) (r : ℕ) (mu : Signature n) :
    (∑ e : {e : StripLowerEdge top r // e.target = mu},
      branchingProduct delta e.val.1.val.val top.val * stripHookProduct delta e.val.1.val e.val.2.val) =
    ∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val := by
  apply Fintype.sum_equiv (stripLowerFiberEquiv top r mu)
  intro e
  rcases e with ⟨⟨row, s⟩, he⟩
  change s.raised = mu at he
  subst mu
  change branchingProduct delta row.val.val top.val * stripHookProduct delta row.val s.val =
    stripHookProduct delta (predecessorStripOfRaise top row s).previous s.val *
      branchingProduct delta (predecessorStripOfRaise top row s).previous.val top.val
  rw [previous_predecessorStripOfRaise]
  exact mul_comm _ _

theorem stripLowerSum_fibres {V : Type*} [AddCommMonoid V] [Module ℝ V] {n : ℕ}
    (delta : ℝ) (top : Signature (n + 1)) (r : ℕ) (f : Signature n → V)
    (s : Finset (Signature n)) (hs : ∀ e : StripLowerEdge top r, e.target ∈ s) :
    (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val •
      (∑ a : row.val.StripIndex r, stripHookProduct delta row.val a.val • f a.raised)) =
    ∑ mu ∈ s, (∑ a : LowerPredecessorStripIndex mu top r,
      stripHookProduct delta a.previous a.val * branchingProduct delta a.previous.val top.val) • f mu := by
  let w : StripLowerEdge top r → ℝ := fun e =>
    branchingProduct delta e.1.val.val top.val * stripHookProduct delta e.1.val e.2.val
  calc
    _ = ∑ e : StripLowerEdge top r, w e • f e.target := by
      rw [Fintype.sum_sigma]
      simp only [w, StripLowerEdge.target, Finset.smul_sum, smul_smul]
    _ = _ := by
      rw [sum_weighted_fibers s StripLowerEdge.target w f hs]
      simp only [w, stripLowerFiber_weight]

theorem strip_branching_test {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature (n + 1)) (r : ℕ) (f : Signature n → V) :
    (∑ s : top.StripIndex (r + 1), stripHookProduct delta top s.val •
      (∑ row : LowerSignature s.raised, branchingProduct delta row.val.val s.raised.val • f row.val)) =
    (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val •
      (∑ s : row.val.StripIndex (r + 1), stripHookProduct delta row.val s.val • f s.raised)) +
    (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val •
      (∑ s : row.val.StripIndex r, stripHookProduct delta row.val s.val • f s.raised)) := by
  let s := stripLowerSupport top r
  let w : StripUpperEdge top (r + 1) → ℝ := fun e =>
    stripHookProduct delta top e.1.val * branchingProduct delta e.2.val.val e.1.raised.val
  have hu (e : StripUpperEdge top (r + 1)) : e.target ∈ s :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hl1 (e : StripLowerEdge top (r + 1)) : e.target ∈ s :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hl0 (e : StripLowerEdge top r) : e.target ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hU : (∑ a : top.StripIndex (r + 1), stripHookProduct delta top a.val •
      (∑ row : LowerSignature a.raised, branchingProduct delta row.val.val a.raised.val • f row.val)) =
      ∑ mu ∈ s, (∑ a : TopStripIndex mu top (r + 1), stripHookProduct delta top a.val *
        branchingProduct delta mu.val a.raised.val) • f mu := by
    calc
      _ = ∑ e : StripUpperEdge top (r + 1), w e • f e.target := by
        rw [Fintype.sum_sigma]
        simp only [w, StripUpperEdge.target, Finset.smul_sum, smul_smul]
      _ = _ := by
        rw [sum_weighted_fibers s StripUpperEdge.target w f hu]
        simp only [w, stripUpperFiber_weight]
  rw [hU, stripLowerSum_fibres delta top (r + 1) f s hl1,
    stripLowerSum_fibres delta top r f s hl0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mu _
  rw [strip_branching_compatibility hd, add_smul]

end CBetaE

end
