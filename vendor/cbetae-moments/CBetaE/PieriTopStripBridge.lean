/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripProductIndices

/-! # Exact top-side source coefficient bridge for arbitrary vertical strips

For every supported strip, the original Pochhammer branching product times
the monic strip hook equals the old source product times the explicit
coupled rational subset term. No one-box decomposition of the strip and
no polynomial Pieri theorem are assumed.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def topStripKernelTerm {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1))) : ℝ :=
  nodeSubsetWeight (1 - delta) (signatureSpectralNode delta top) s *
    ∏ k ∈ s, ∏ j : Fin n, topStripCrossFactor delta mu top k j

theorem source_top_strip_coefficient_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hs : top.CanRaiseSet s) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces mu.val (top.raiseSet s hs).val) :
    stripHookProduct delta top s * branchingProduct delta mu.val (top.raiseSet s hs).val =
      branchingProduct delta mu.val top.val * topStripKernelTerm delta mu top s := by
  let x := signatureSpectralNode delta top
  have hf (i j : Fin n) :
      (if i ≤ j then branchFactor delta ((top.raiseSet s hs).val i.castSucc) (mu.val i) (mu.val j)
        ((top.raiseSet s hs).val j.succ) (j.val - i.val) else 1) *
        (if i ≤ j then stripPairHook delta x s i.castSucc j.succ else 1) =
      ((if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j)
        (top.val j.succ) (j.val - i.val) else 1) *
        (if i ≤ j then (if i.castSucc ∈ s then topStripCrossFactor delta mu top i.castSucc j else 1) *
          (if j.succ ∈ s then topStripCrossFactor delta mu top j.succ i else 1) else 1)) *
        (if i ≤ j then stripPairKernel (1 - delta) x s i.castSucc j.succ else 1) := by
    by_cases hij : i ≤ j
    · simp only [hij, ite_true]
      exact branchFactor_top_strip_hook hd mu top s hs hi hi' i j hij
    · simp only [hij, ite_false, mul_one]
  have hp : branchingProduct delta mu.val (top.raiseSet s hs).val * stripHookProduct delta top s =
      branchingProduct delta mu.val top.val *
        (∏ k ∈ s, ∏ j : Fin n, topStripCrossFactor delta mu top k j) *
        nodeSubsetWeight (1 - delta) x s := by
    rw [stripHookProduct_eq_triangle]
    unfold branchingProduct
    calc
      _ = ∏ i : Fin n, ∏ j : Fin n,
          (if i ≤ j then branchFactor delta ((top.raiseSet s hs).val i.castSucc) (mu.val i) (mu.val j)
            ((top.raiseSet s hs).val j.succ) (j.val - i.val) else 1) *
          (if i ≤ j then stripPairHook delta x s i.castSucc j.succ else 1) := by
        simp only [Finset.prod_mul_distrib, x]
      _ = ∏ i : Fin n, ∏ j : Fin n,
          ((if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j)
            (top.val j.succ) (j.val - i.val) else 1) *
          (if i ≤ j then (if i.castSucc ∈ s then topStripCrossFactor delta mu top i.castSucc j else 1) *
            (if j.succ ∈ s then topStripCrossFactor delta mu top j.succ i else 1) else 1)) *
          (if i ≤ j then stripPairKernel (1 - delta) x s i.castSucc j.succ else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        exact hf i j
      _ = _ := by
        simp_rw [Finset.prod_mul_distrib]
        rw [prod_strip_cross_indices, ← nodeSubsetWeight_eq_strip_triangle]
  calc
    _ = branchingProduct delta mu.val (top.raiseSet s hs).val * stripHookProduct delta top s := mul_comm _ _
    _ = _ := hp
    _ = _ := by unfold topStripKernelTerm; dsimp only [x]; ring

end CBetaE

end
