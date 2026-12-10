/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerStripProducts

/-! # The full lower-strip coefficient bridge from source Pochhammer weights -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def lowerStripKernelTerm {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n)) : ℝ :=
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  nodeSubsetWeight (delta - 1) y s *
    ∏ k ∈ s, ∏ a : Fin (n + 1), (x a - y k) / (x a - y k + 1 - delta)

theorem lowerStripKernelTerm_raiseSet {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n)) (hs : mu.CanRaiseSet s) :
    lowerStripKernelTerm delta (mu.raiseSet s hs) top s =
      nodeSubsetWeight (delta - 1) (signatureSpectralNode delta (mu.raiseSet s hs)) s *
        ∏ k ∈ s, ∏ a : Fin (n + 1), lowerStripCrossFactor delta mu top k a := by
  dsimp only [lowerStripKernelTerm]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  apply Finset.prod_congr rfl
  intro a _
  simp only [signatureSpectralNode_raiseSet, hk, ite_true, lowerStripCrossFactor]
  congr 1 <;> ring

theorem source_lower_strip_coefficient_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n))
    (hs : mu.CanRaiseSet s) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces (mu.raiseSet s hs).val top.val) :
    stripHookProduct delta mu s * branchingProduct delta mu.val top.val =
      branchingProduct delta (mu.raiseSet s hs).val top.val *
        lowerStripKernelTerm delta (mu.raiseSet s hs) top s := by
  let y := signatureSpectralNode delta mu
  let z := signatureSpectralNode delta (mu.raiseSet s hs)
  have hf (i j : Fin n) :
      ((if i ≤ j then branchFactor delta (top.val i.castSucc) ((mu.raiseSet s hs).val i)
        ((mu.raiseSet s hs).val j) (top.val j.succ) (j.val - i.val) else 1) *
      (if i ≤ j then stripPairKernel (delta - 1) z s i j else 1)) *
      (if i ≤ j then (if i ∈ s then lowerStripCrossFactor delta mu top i j.succ else 1) *
        (if j ∈ s then lowerStripCrossFactor delta mu top j i.castSucc else 1) else 1) =
      (if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j)
        (top.val j.succ) (j.val - i.val) else 1) *
      (if i ≤ j then stripPairHook delta y s i j else 1) := by
    by_cases hij : i ≤ j
    · simp only [hij, ite_true]
      exact branchFactor_lower_strip_hook hd mu top s hs hi hi' i j hij
    · simp only [hij, ite_false, mul_one]
  have hp :
      (∏ i : Fin n, ∏ j : Fin n,
        ((if i ≤ j then branchFactor delta (top.val i.castSucc) ((mu.raiseSet s hs).val i)
          ((mu.raiseSet s hs).val j) (top.val j.succ) (j.val - i.val) else 1) *
        (if i ≤ j then stripPairKernel (delta - 1) z s i j else 1)) *
        (if i ≤ j then (if i ∈ s then lowerStripCrossFactor delta mu top i j.succ else 1) *
          (if j ∈ s then lowerStripCrossFactor delta mu top j i.castSucc else 1) else 1)) =
      ∏ i : Fin n, ∏ j : Fin n,
        (if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j)
          (top.val j.succ) (j.val - i.val) else 1) *
        (if i ≤ j then stripPairHook delta y s i j else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact hf i j
  simp only [Finset.prod_mul_distrib] at hp
  rw [← nodeSubsetWeight_eq_lower_triangle, prod_lower_strip_cross_indices,
    ← stripHookProduct_eq_lower_triangle] at hp
  change branchingProduct delta (mu.raiseSet s hs).val top.val *
      nodeSubsetWeight (delta - 1) z s * (∏ k ∈ s, ∏ a : Fin (n + 1), lowerStripCrossFactor delta mu top k a) =
    branchingProduct delta mu.val top.val * stripHookProduct delta mu s at hp
  rw [lowerStripKernelTerm_raiseSet]
  change _ = branchingProduct delta (mu.raiseSet s hs).val top.val *
    (nodeSubsetWeight (delta - 1) z s * _)
  rw [← mul_assoc, hp, mul_comm]

end CBetaE

end
