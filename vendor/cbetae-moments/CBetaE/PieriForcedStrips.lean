/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripWallCoefficient

/-! # Minimal forced strips at all feasible upper-wall defects -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def upperStripDefects {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun k => top.val k.castSucc < mu.val k)

@[simp]
theorem mem_upperStripDefects {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) :
    k ∈ upperStripDefects mu top ↔ top.val k.castSucc < mu.val k := by simp [upperStripDefects]

def forcedLowerSignature {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) : Signature n :=
  ⟨fun k => min (mu.val k) (top.val k.castSucc), fun _a _b hab =>
    min_le_min (mu.property hab) (top.property (Fin.castSucc_le_castSucc_iff.mpr hab))⟩

theorem forcedLowerSignature_interlaces {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) : Interlaces (forcedLowerSignature mu top).val top.val := by
  intro k
  exact ⟨le_min (hlow k) (top.property (by exact_mod_cast Nat.le_succ k.val)), min_le_right _ _⟩

theorem forcedLowerSignature_add_indicator {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) (k : Fin n) :
    (forcedLowerSignature mu top).val k + (if k ∈ upperStripDefects mu top then 1 else 0) = mu.val k := by
  by_cases hk : top.val k.castSucc < mu.val k
  · have h := hupp k
    simp only [forcedLowerSignature, mem_upperStripDefects, hk, ite_true, min_eq_right hk.le]
    omega
  · simp only [forcedLowerSignature, mem_upperStripDefects, hk, ite_false, Nat.add_zero,
      min_eq_left (le_of_not_gt hk)]

theorem forcedLowerSignature_canRaiseSet {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    (forcedLowerSignature mu top).CanRaiseSet (upperStripDefects mu top) := by
  intro a b hab
  simp only [forcedLowerSignature_add_indicator mu top hupp]
  exact mu.property hab

theorem forcedLowerSignature_raiseSet {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    (forcedLowerSignature mu top).raiseSet (upperStripDefects mu top)
      (forcedLowerSignature_canRaiseSet mu top hupp) = mu := by
  apply Subtype.ext
  funext k
  exact forcedLowerSignature_add_indicator mu top hupp k

theorem forcedLowerSignature_wall {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (k : Fin n) (hk : k ∈ upperStripDefects mu top) :
    (forcedLowerSignature mu top).val k = top.val k.castSucc :=
  min_eq_right (le_of_lt ((mem_upperStripDefects mu top k).mp hk))

theorem forced_top_interlaces {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    Interlaces mu.val (fun a => top.val a + if a ∈ (upperStripDefects mu top).map Fin.castSuccEmb then 1 else 0) := by
  intro j
  constructor
  · by_cases hj : j.succ ∈ (upperStripDefects mu top).map Fin.castSuccEmb
    · obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hj
      have hidx : j ≤ k := by
        have hval := congrArg Fin.val he
        simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_succ] at hval
        exact (show j.val ≤ k.val by omega)
      have hd := (mem_upperStripDefects mu top k).mp hk
      have hu := hupp k
      have hm := mu.property hidx
      simp only [hj, ite_true]
      have he' : top.val k.castSucc = top.val j.succ := congrArg top.val he
      omega
    · simpa only [hj, ite_false, Nat.add_zero] using hlow j
  · by_cases hj : j ∈ upperStripDefects mu top
    · have hm : j.castSucc ∈ (upperStripDefects mu top).map Fin.castSuccEmb := by simpa using hj
      simpa only [hm, ite_true] using hupp j
    · have hm : j.castSucc ∉ (upperStripDefects mu top).map Fin.castSuccEmb := by simpa using hj
      have hb : mu.val j ≤ top.val j.castSucc := le_of_not_gt (by simpa using hj)
      simpa only [hm, ite_false, Nat.add_zero] using hb

theorem forced_top_canRaiseSet {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    top.CanRaiseSet ((upperStripDefects mu top).map Fin.castSuccEmb) := by
  have hi := forced_top_interlaces mu top hlow hupp
  apply Fin.antitone_iff_succ_le.mpr
  intro j
  exact (hi j).1.trans (hi j).2

theorem source_forced_strip_coefficient {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) :
    stripHookProduct delta top ((upperStripDefects mu top).map Fin.castSuccEmb) *
      branchingProduct delta mu.val
        (top.raiseSet ((upperStripDefects mu top).map Fin.castSuccEmb) (forced_top_canRaiseSet mu top hlow hupp)).val =
    stripHookProduct delta (forcedLowerSignature mu top) (upperStripDefects mu top) *
      branchingProduct delta (forcedLowerSignature mu top).val top.val := by
  have h := source_strip_wall_coefficient hd (forcedLowerSignature mu top) top
    (forcedLowerSignature_interlaces mu top hlow) (upperStripDefects mu top)
    (forcedLowerSignature_canRaiseSet mu top hupp) (forced_top_canRaiseSet mu top hlow hupp)
    (forcedLowerSignature_wall mu top)
  rwa [forcedLowerSignature_raiseSet mu top hupp] at h

end CBetaE

end
