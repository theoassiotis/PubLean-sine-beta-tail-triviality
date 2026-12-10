/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedKernelReduction
public import CBetaE.PieriForcedStrips
public import CBetaE.PieriStripDisjointMoves

/-! # Retained-node kernels for the actual forced source signatures -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem forcedLowerSignature_spectral {n : ℕ} (delta : ℝ) (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) (j : Fin n) :
    signatureSpectralNode delta mu j = signatureSpectralNode delta (forcedLowerSignature mu top) j +
      if j ∈ upperStripDefects mu top then 1 else 0 := by
  have h := signatureSpectralNode_raiseSet delta (forcedLowerSignature mu top) (upperStripDefects mu top)
    (forcedLowerSignature_canRaiseSet mu top hupp) j
  rwa [forcedLowerSignature_raiseSet mu top hupp] at h

theorem forced_shifted_node_wall {n : ℕ} (delta : ℝ) (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) (j : Fin n) (hj : j ∈ upperStripDefects mu top) :
    signatureSpectralNode delta mu j + (delta - 1) = signatureSpectralNode delta top j.castSucc := by
  have hj' := (mem_upperStripDefects mu top j).mp hj
  have hp : mu.val j = top.val j.castSucc + 1 := by have h := hupp j; omega
  have hg := signatureSpectralNode_cross_sub delta top mu j.castSucc j
  rw [hp] at hg
  simp only [Nat.cast_add, Nat.cast_one, Fin.val_castSucc, sub_self, zero_add, mul_one] at hg
  linarith only [hg]

theorem top_forced_source_kernel {n : ℕ} (delta : ℝ) (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (a : Finset (Fin (n + 1))) (hdisj : Disjoint a ((upperStripDefects mu top).map Fin.castSuccEmb)) :
    topStripKernelTerm delta mu
      (top.raiseSet ((upperStripDefects mu top).map Fin.castSuccEmb) (forced_top_canRaiseSet mu top hlow hupp)) a =
    stripUnionCorrection delta top ((upperStripDefects mu top).map Fin.castSuccEmb) a *
      restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) a := by
  let d := upperStripDefects mu top
  let f := d.map Fin.castSuccEmb
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  have h := restrictedUpperKernel_shift_forced x (fun j => y j + (delta - 1)) Fin.castSuccEmb d a
    (1 - delta) hdisj (forced_shifted_node_wall delta mu top hupp)
  have hx : (fun i => x i + if i ∈ f then 1 else 0) =
      signatureSpectralNode delta (top.raiseSet f (forced_top_canRaiseSet mu top hlow hupp)) := by
    funext i
    exact (signatureSpectralNode_raiseSet delta top f (forced_top_canRaiseSet mu top hlow hupp) i).symm
  rw [hx, show 1 - (1 - delta) = delta by ring] at h
  have hcross (u v : ℝ) : (u - (v + (delta - 1)) - (1 - delta)) / (u - (v + (delta - 1))) =
      (u - v) / (u - v + 1 - delta) := by congr 1 <;> ring
  change nodeSubsetWeight (1 - delta)
      (signatureSpectralNode delta (top.raiseSet f (forced_top_canRaiseSet mu top hlow hupp))) a *
    (∏ i ∈ a, ∏ j : Fin n,
      (signatureSpectralNode delta (top.raiseSet f (forced_top_canRaiseSet mu top hlow hupp)) i -
        (y j + (delta - 1)) - (1 - delta)) /
      (signatureSpectralNode delta (top.raiseSet f (forced_top_canRaiseSet mu top hlow hupp)) i -
        (y j + (delta - 1)))) = _ at h
  simp_rw [hcross] at h
  have hc : (∏ i ∈ a, ∏ j ∈ d, hookGapFactor delta (x i - x (Fin.castSuccEmb j))) =
      stripUnionCorrection delta top f a := by
    unfold stripUnionCorrection
    simp only [f, Finset.prod_map]
    rfl
  rw [hc] at h
  exact h

theorem lower_forced_source_kernel {n : ℕ} (delta : ℝ) (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (b : Finset (Fin n)) (hdisj : Disjoint b (upperStripDefects mu top)) :
    lowerStripKernelTerm delta (forcedLowerSignature mu top) top b =
    stripUnionCorrection delta (forcedLowerSignature mu top) (upperStripDefects mu top) b *
      restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) b := by
  let d := upperStripDefects mu top
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  let z := signatureSpectralNode delta (forcedLowerSignature mu top)
  have h := restrictedLowerKernel_shift_forced x (fun j => y j + (delta - 1)) Fin.castSuccEmb d b
    (1 - delta) hdisj (forced_shifted_node_wall delta mu top hupp)
  have hy : (fun j => y j + (delta - 1) - if j ∈ d then 1 else 0) =
      fun j => z j + (delta - 1) := by
    funext j
    have he := forcedLowerSignature_spectral delta mu top hupp j
    change y j = z j + if j ∈ d then 1 else 0 at he
    rw [he]
    ring
  rw [hy, show 1 - (1 - delta) = delta by ring] at h
  have hcross (u v : ℝ) : (u - (v + (delta - 1)) - (1 - delta)) / (u - (v + (delta - 1))) =
      (u - v) / (u - v + 1 - delta) := by congr 1 <;> ring
  change nodeSubsetWeight (-(1 - delta)) (fun j => z j + (delta - 1)) b *
      (∏ j ∈ b, ∏ i : Fin (n + 1), (x i - (z j + (delta - 1)) - (1 - delta)) /
        (x i - (z j + (delta - 1)))) = _ at h
  simp_rw [hcross, show -(1 - delta) = delta - 1 by ring, nodeSubsetWeight_translate] at h
  have hc : (∏ k ∈ b, ∏ j ∈ d, hookGapFactor delta
      ((y k + (delta - 1)) - (y j + (delta - 1)) + 1)) =
      stripUnionCorrection delta (forcedLowerSignature mu top) d b := by
    apply Finset.prod_congr rfl
    intro k hk
    apply Finset.prod_congr rfl
    intro j hj
    have hkd : k ∉ d := fun hd => (Finset.disjoint_left.mp hdisj) hk hd
    have hek := forcedLowerSignature_spectral delta mu top hupp k
    have hej := forcedLowerSignature_spectral delta mu top hupp j
    change y k = z k + if k ∈ d then 1 else 0 at hek
    change y j = z j + if j ∈ d then 1 else 0 at hej
    simp only [hkd, hj, ite_false, ite_true, add_zero] at hek hej
    change hookGapFactor delta _ = hookGapFactor delta (z k - z j)
    rw [hek, hej]
    congr 1
    ring
  rw [hc] at h
  exact h

end CBetaE

end
