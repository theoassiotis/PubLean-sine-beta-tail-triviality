/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OneBoxPieriIndices
public import Mathlib.Algebra.Module.BigOperators

/-! # Linear extension of the checked one-box branching compatibility

Finite branching paths are regrouped by their target signature. This gives
the compatibility identity against any vector-valued test function.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_weighted_fibers {I J V : Type*} [Fintype I] [DecidableEq J]
    [AddCommMonoid V] [Module ℝ V] (s : Finset J) (target : I → J)
    (w : I → ℝ) (f : J → V) (hs : ∀ i, target i ∈ s) :
    (∑ i, w i • f (target i)) =
      ∑ j ∈ s, (∑ i : {i : I // target i = j}, w i.val) • f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => hs i)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i : {i : I // target i = j}, w i.val • f (target i.val) :=
      Finset.sum_subtype _ (by intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    _ = ∑ i : {i : I // target i = j}, w i.val • f j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [i.property]
    _ = _ := Finset.sum_smul.symm

theorem oneBoxUpperFiber_weight {n : ℕ} (delta : ℝ) (top : Signature (n + 1)) (mu : Signature n) :
    (∑ e : {e : OneBoxUpperEdge top // e.target = mu},
      oneBoxHookProduct delta top e.val.1.val * branchingProduct delta e.val.2.val.val e.val.1.raised.val) =
      ∑ k : TopRaiseIndex mu top, oneBoxHookProduct delta top k.val *
        branchingProduct delta mu.val k.raised.val := by
  apply Fintype.sum_equiv (oneBoxUpperFiberEquiv top mu)
  intro e
  change oneBoxHookProduct delta top e.val.1.val *
    branchingProduct delta e.val.2.val.val e.val.1.raised.val =
      oneBoxHookProduct delta top e.val.1.val * branchingProduct delta mu.val e.val.1.raised.val
  rw [show e.val.2.val = mu from e.property]

theorem oneBoxLowerFiber_weight {n : ℕ} (delta : ℝ) (top : Signature (n + 1)) (mu : Signature n) :
    (∑ e : {e : OneBoxLowerEdge top // e.target = mu},
      branchingProduct delta e.val.1.val.val top.val * oneBoxHookProduct delta e.val.1.val e.val.2.val) =
      ∑ k : LowerPredecessorIndex mu top, oneBoxHookProduct delta k.previous k.val *
        branchingProduct delta k.previous.val top.val := by
  apply Fintype.sum_equiv (oneBoxLowerFiberEquiv top mu)
  intro e
  rcases e with ⟨⟨row, k⟩, he⟩
  change k.raised = mu at he
  subst mu
  change branchingProduct delta row.val.val top.val * oneBoxHookProduct delta row.val k.val =
    oneBoxHookProduct delta (predecessorIndexOfRaise top row k).previous k.val *
      branchingProduct delta (predecessorIndexOfRaise top row k).previous.val top.val
  rw [previous_predecessorIndexOfRaise]
  exact mul_comm _ _

theorem lowerSignatureFiber_weight {n : ℕ} (delta : ℝ) (top : Signature (n + 1)) (mu : Signature n) :
    (∑ row : {row : LowerSignature top // row.val = mu}, branchingProduct delta row.val.val.val top.val) =
      branchingCoefficient delta mu top := by
  by_cases hi : Interlaces mu.val top.val
  · let row : {row : LowerSignature top // row.val = mu} := ⟨⟨mu, hi⟩, rfl⟩
    have : Subsingleton {row : LowerSignature top // row.val = mu} :=
      ⟨fun a b => Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
    rw [Fintype.sum_subsingleton _ row, branchingCoefficient_of_interlaces delta mu top hi]
  · have : IsEmpty {row : LowerSignature top // row.val = mu} := ⟨fun row => by
      apply hi
      have h := row.val.property
      rw [row.property] at h
      exact h⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty,
      branchingCoefficient_of_not_interlaces delta mu top hi]

/-- The coefficient compatibility extends to every test function by finite
linearity; no property of the test polynomials is assumed. -/
theorem oneBox_branching_test {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature (n + 1)) (f : Signature n → V) :
    (∑ k : top.RaiseIndex, oneBoxHookProduct delta top k.val •
      (∑ row : LowerSignature k.raised, branchingProduct delta row.val.val k.raised.val • f row.val)) =
      (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val • f row.val) +
        ∑ row : LowerSignature top, branchingProduct delta row.val.val top.val •
          (∑ k : row.val.RaiseIndex, oneBoxHookProduct delta row.val k.val • f k.raised) := by
  let s := oneBoxLowerSupport top
  let wu : OneBoxUpperEdge top → ℝ := fun e =>
    oneBoxHookProduct delta top e.1.val * branchingProduct delta e.2.val.val e.1.raised.val
  let wl : OneBoxLowerEdge top → ℝ := fun e =>
    branchingProduct delta e.1.val.val top.val * oneBoxHookProduct delta e.1.val e.2.val
  have hu (e : OneBoxUpperEdge top) : e.target ∈ s := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hl (e : OneBoxLowerEdge top) : e.target ∈ s := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hb (row : LowerSignature top) : row.val ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ row))
  have hU : (∑ k : top.RaiseIndex, oneBoxHookProduct delta top k.val •
      (∑ row : LowerSignature k.raised, branchingProduct delta row.val.val k.raised.val • f row.val)) =
      ∑ mu ∈ s, (∑ k : TopRaiseIndex mu top, oneBoxHookProduct delta top k.val *
        branchingProduct delta mu.val k.raised.val) • f mu := by
    calc
      _ = ∑ e : OneBoxUpperEdge top, wu e • f e.target := by
        rw [Fintype.sum_sigma]
        simp only [wu, OneBoxUpperEdge.target, Finset.smul_sum, smul_smul]
      _ = _ := by
        rw [sum_weighted_fibers s OneBoxUpperEdge.target wu f hu]
        simp only [wu, oneBoxUpperFiber_weight]
  have hL : (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val •
      (∑ k : row.val.RaiseIndex, oneBoxHookProduct delta row.val k.val • f k.raised)) =
      ∑ mu ∈ s, (∑ k : LowerPredecessorIndex mu top, oneBoxHookProduct delta k.previous k.val *
        branchingProduct delta k.previous.val top.val) • f mu := by
    calc
      _ = ∑ e : OneBoxLowerEdge top, wl e • f e.target := by
        rw [Fintype.sum_sigma]
        simp only [wl, OneBoxLowerEdge.target, Finset.smul_sum, smul_smul]
      _ = _ := by
        rw [sum_weighted_fibers s OneBoxLowerEdge.target wl f hl]
        simp only [wl, oneBoxLowerFiber_weight]
  have hB : (∑ row : LowerSignature top, branchingProduct delta row.val.val top.val • f row.val) =
      ∑ mu ∈ s, branchingCoefficient delta mu top • f mu := by
    rw [sum_weighted_fibers s (fun row : LowerSignature top => row.val)
      (fun row => branchingProduct delta row.val.val top.val) f hb]
    simp only [lowerSignatureFiber_weight]
  rw [hU, hB, hL, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mu _
  rw [oneBox_branching_compatibility hd, add_smul]

end CBetaE

end
