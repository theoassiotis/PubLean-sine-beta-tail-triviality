/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedSourceKernels

/-! # Normalizing genuine source strip summands at forced upper walls -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def forcedSourceCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) : ℝ :=
  stripHookProduct delta (forcedLowerSignature mu top) (upperStripDefects mu top) *
    branchingProduct delta (forcedLowerSignature mu top).val top.val

theorem forcedSourceCoefficient_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    0 < forcedSourceCoefficient delta mu top :=
  mul_pos (stripHookProduct_pos hd _ _ (forcedLowerSignature_canRaiseSet mu top hupp))
    (branchingProduct_pos hd (forcedLowerSignature mu top).property (forcedLowerSignature_interlaces mu top hlow))

theorem source_top_forced_strip_normalization {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (a : Finset (Fin (n + 1))) (ha : Disjoint ((upperStripDefects mu top).map Fin.castSuccEmb) a)
    (hs : top.CanRaiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a))
    (hi' : Interlaces mu.val (top.raiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) hs).val) :
    stripHookProduct delta top (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) *
      branchingProduct delta mu.val (top.raiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) hs).val =
    forcedSourceCoefficient delta mu top *
      restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) a := by
  let f := (upperStripDefects mu top).map Fin.castSuccEmb
  have hf := forced_top_canRaiseSet mu top hlow hupp
  have hb := top.canRaiseSet_after_disjoint f a hf ha hs
  have hfinal := top.raiseSet_disjoint_union f a hf ha hs
  have hbridge := source_top_strip_coefficient_identity hd mu (top.raiseSet f hf) a hb
    (forced_top_interlaces mu top hlow hupp) (by rw [hfinal]; exact hi')
  rw [hfinal, top_forced_source_kernel delta mu top hlow hupp a ha.symm] at hbridge
  have hhook := stripHookProduct_disjoint_union delta top f a hf ha
  have hbase := source_forced_strip_coefficient hd mu top hlow hupp
  have hcorr := stripUnionCorrection_pos hd top f a hf ha
  apply mul_right_cancel₀ hcorr.ne'
  calc
    _ = (stripHookProduct delta top (f ∪ a) * stripUnionCorrection delta top f a) *
        branchingProduct delta mu.val (top.raiseSet (f ∪ a) hs).val := by ring
    _ = (stripHookProduct delta top f * stripHookProduct delta (top.raiseSet f hf) a) *
        branchingProduct delta mu.val (top.raiseSet (f ∪ a) hs).val := by rw [hhook]
    _ = stripHookProduct delta top f *
        (branchingProduct delta mu.val (top.raiseSet f hf).val *
          (stripUnionCorrection delta top f a *
            restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
              (fun j => signatureSpectralNode delta mu j + (delta - 1))
              (Finset.univ \ f) (Finset.univ \ upperStripDefects mu top) a)) := by
      rw [mul_assoc, hbridge]
    _ = _ := by
      change stripHookProduct delta top f * branchingProduct delta mu.val (top.raiseSet f hf).val =
        forcedSourceCoefficient delta mu top at hbase
      rw [← hbase]
      ring

theorem predecessorStrip_defects_subset {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) : upperStripDefects mu top ⊆ s.val := by
  intro k hk
  exact (predecessorStrip_forced_at_upper_wall s k ((mem_upperStripDefects mu top k).mp hk)).1

theorem predecessorStrip_residual_add {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : LowerPredecessorStripIndex mu top r) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) (k : Fin n) :
    s.previous.val k + (if k ∈ s.val \ upperStripDefects mu top then 1 else 0) =
      (forcedLowerSignature mu top).val k := by
  have hrec := s.previous_add_indicator k
  have hforce := forcedLowerSignature_add_indicator mu top hupp k
  by_cases hk : k ∈ upperStripDefects mu top
  · have hks := predecessorStrip_defects_subset s hk
    simp only [Finset.mem_sdiff, hk, hks, not_true_eq_false, and_false, ite_false, ite_true,
      Nat.add_zero] at hrec hforce ⊢
    omega
  · simp only [Finset.mem_sdiff, hk, not_false_eq_true, and_true, ite_false, Nat.add_zero] at hforce ⊢
    rw [hforce]
    exact hrec

theorem source_lower_forced_strip_normalization {n r : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (s : LowerPredecessorStripIndex mu top r) :
    stripHookProduct delta s.previous s.val * branchingProduct delta s.previous.val top.val =
    forcedSourceCoefficient delta mu top *
      restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) (s.val \ upperStripDefects mu top) := by
  let d := upperStripDefects mu top
  let b := s.val \ d
  let nu := forcedLowerSignature mu top
  have hdb : Disjoint d b := Finset.disjoint_left.mpr (fun k hk hb => (Finset.mem_sdiff.mp hb).2 hk)
  have hnu : nu.CanRaiseSet d := forcedLowerSignature_canRaiseSet mu top hupp
  have hb : s.previous.CanRaiseSet b := by
    intro i j hij
    change (s.previous.val j + if j ∈ s.val \ upperStripDefects mu top then 1 else 0) ≤
      (s.previous.val i + if i ∈ s.val \ upperStripDefects mu top then 1 else 0)
    rw [predecessorStrip_residual_add s hupp, predecessorStrip_residual_add s hupp]
    exact nu.property hij
  have hrec : s.previous.raiseSet b hb = nu := by
    apply Subtype.ext
    funext k
    exact predecessorStrip_residual_add s hupp k
  have hub : b ∪ d = s.val := Finset.sdiff_union_of_subset (predecessorStrip_defects_subset s)
  have hbridge := source_lower_strip_coefficient_identity hd s.previous top b hb s.interlaces
    (by rw [hrec]; exact forcedLowerSignature_interlaces mu top hlow)
  rw [hrec, lower_forced_source_kernel delta mu top hupp b hdb.symm] at hbridge
  have hhook := stripHookProduct_disjoint_union delta s.previous b d hb hdb.symm
  rw [hub, stripUnionCorrection_swap_raiseSet delta s.previous b d hb hdb.symm, hrec] at hhook
  have hc := stripUnionCorrection_pos hd nu d b hnu hdb
  apply mul_right_cancel₀ hc.ne'
  calc
    _ = (stripHookProduct delta s.previous s.val * stripUnionCorrection delta nu d b) *
        branchingProduct delta s.previous.val top.val := by ring
    _ = (stripHookProduct delta s.previous b * stripHookProduct delta nu d) *
        branchingProduct delta s.previous.val top.val := by rw [hhook]
    _ = stripHookProduct delta nu d * (branchingProduct delta nu.val top.val *
        (stripUnionCorrection delta nu d b *
          restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
            (fun j => signatureSpectralNode delta mu j + (delta - 1))
            (Finset.univ \ d.map Fin.castSuccEmb) (Finset.univ \ d) b)) := by
      calc
        _ = stripHookProduct delta nu d *
          (stripHookProduct delta s.previous b * branchingProduct delta s.previous.val top.val) := by ring
        _ = _ := by rw [hbridge]
    _ = _ := by unfold forcedSourceCoefficient; dsimp only [nu, d, b]; ring

end CBetaE

end
