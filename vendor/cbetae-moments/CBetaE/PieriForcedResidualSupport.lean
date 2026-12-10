/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripSourceCoefficients

/-! # Nonzero retained-node terms give genuine source moves -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem top_forced_residual_support {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (a : Finset (Fin (n + 1))) (ha : Disjoint ((upperStripDefects mu top).map Fin.castSuccEmb) a)
    (hne : restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
      (fun j => signatureSpectralNode delta mu j + (delta - 1))
      (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
      (Finset.univ \ upperStripDefects mu top) a ≠ 0) :
    ∃ hs : top.CanRaiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a),
      Interlaces mu.val (top.raiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) hs).val := by
  let f := (upperStripDefects mu top).map Fin.castSuccEmb
  have hf := forced_top_canRaiseSet mu top hlow hupp
  have hc := stripUnionCorrection_pos hd top f a hf ha
  have hker : topStripKernelTerm delta mu (top.raiseSet f hf) a ≠ 0 := by
    rw [top_forced_source_kernel delta mu top hlow hupp a ha.symm]
    exact mul_ne_zero hc.ne' hne
  have hsupp := topStripKernelTerm_support_of_ne_zero delta mu (top.raiseSet f hf)
    (forced_top_interlaces mu top hlow hupp) a hker
  have hs := top.canRaiseSet_union_of_after f a hf ha hsupp.1
  have he := top.raiseSet_disjoint_union f a hf ha hs
  have hi : Interlaces mu.val ((top.raiseSet f hf).raiseSet a hsupp.1).val := hsupp.2
  rw [he] at hi
  exact ⟨hs, hi⟩

theorem lower_forced_residual_support {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (b : Finset (Fin n)) (hb : Disjoint (upperStripDefects mu top) b)
    (hne : restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
      (fun j => signatureSpectralNode delta mu j + (delta - 1))
      (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
      (Finset.univ \ upperStripDefects mu top) b ≠ 0) :
    ∃ s : LowerPredecessorStripIndex mu top ((upperStripDefects mu top) ∪ b).card,
      s.val = (upperStripDefects mu top) ∪ b := by
  let d := upperStripDefects mu top
  let nu := forcedLowerSignature mu top
  have hnu := forcedLowerSignature_canRaiseSet mu top hupp
  have hi := forcedLowerSignature_interlaces mu top hlow
  have hc := stripUnionCorrection_pos hd nu d b hnu hb
  have hker : lowerStripKernelTerm delta nu top b ≠ 0 := by
    rw [lower_forced_source_kernel delta mu top hupp b hb.symm]
    exact mul_ne_zero hc.ne' hne
  have hgap := lowerStripKernelTerm_support_of_ne_zero delta nu top hi b hker
  let a : LowerStripIndex nu top b.card := ⟨b, rfl, hgap⟩
  let rho := a.previous hi
  have hrec (k : Fin n) : rho.val k + (if k ∈ d ∪ b then 1 else 0) = mu.val k := by
    have h1 := a.previous_add_indicator hi k
    have h2 := forcedLowerSignature_add_indicator mu top hupp k
    change rho.val k + (if k ∈ b then 1 else 0) = nu.val k at h1
    change nu.val k + (if k ∈ d then 1 else 0) = mu.val k at h2
    by_cases hkd : k ∈ d
    · have hkb : k ∉ b := fun h => (Finset.disjoint_left.mp hb) hkd h
      simp only [hkd, hkb, Finset.mem_union, true_or, ite_true, ite_false, Nat.add_zero] at h1 h2 ⊢
      omega
    · simp only [hkd, Finset.mem_union, false_or, ite_false, Nat.add_zero] at h2 ⊢
      omega
  have hval (k : Fin n) : rho.val k = mu.val k - if k ∈ d ∪ b then 1 else 0 := by
    have h := hrec k
    split_ifs at h ⊢ <;> omega
  refine ⟨⟨d ∪ b, rfl, ?_, ?_, ?_⟩, rfl⟩
  · intro k hk
    have h := hrec k
    simp only [hk, ite_true] at h
    omega
  · intro i j hij
    change (mu.val j - if j ∈ d ∪ b then 1 else 0) ≤ (mu.val i - if i ∈ d ∪ b then 1 else 0)
    rw [← hval i, ← hval j]
    exact rho.property hij
  · intro k
    change top.val k.succ ≤ (mu.val k - if k ∈ d ∪ b then 1 else 0) ∧
      (mu.val k - if k ∈ d ∪ b then 1 else 0) ≤ top.val k.castSucc
    rw [← hval k]
    exact a.interlaces hi k

end CBetaE

end
