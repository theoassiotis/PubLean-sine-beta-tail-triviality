/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerStripBridge
public import CBetaE.PieriLowerStripIndices

/-! # Exact lower-strip support and the full predecessor subset sum -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem lowerStripKernelTerm_eq_zero_of_wall {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n))
    (k : Fin n) (hk : k ∈ s) (hpart : mu.val k = top.val k.succ) :
    lowerStripKernelTerm delta mu top s = 0 := by
  have hnode : signatureSpectralNode delta top k.succ - signatureSpectralNode delta mu k = 0 := by
    rw [signatureSpectralNode_cross_sub, hpart]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_self]
    ring
  dsimp only [lowerStripKernelTerm]
  have hz : (∏ j ∈ s, ∏ a : Fin (n + 1),
      (signatureSpectralNode delta top a - signatureSpectralNode delta mu j) /
        (signatureSpectralNode delta top a - signatureSpectralNode delta mu j + 1 - delta)) = 0 := by
    apply Finset.prod_eq_zero hk
    apply Finset.prod_eq_zero (Finset.mem_univ k.succ)
    rw [hnode, zero_div]
  rw [hz, mul_zero]

theorem lowerStripKernelTerm_support_of_ne_zero {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin n)) (hne : lowerStripKernelTerm delta mu top s ≠ 0) :
    ∀ k ∈ s, top.val k.succ < mu.val k := by
  intro k hk
  by_contra h
  have he : mu.val k = top.val k.succ := le_antisymm (le_of_not_gt h) (hi k).1
  exact hne (lowerStripKernelTerm_eq_zero_of_wall delta mu top s k hk he)

theorem lowerStripKernelTerm_eq_zero_of_not_supported {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin n)) (hbad : ¬ ∀ k ∈ s, top.val k.succ < mu.val k) :
    lowerStripKernelTerm delta mu top s = 0 := by
  by_contra hne
  exact hbad (lowerStripKernelTerm_support_of_ne_zero delta mu top hi s hne)

theorem lowerStripKernelTerm_pos_of_supported {n r : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : LowerStripIndex mu top r) : 0 < lowerStripKernelTerm delta mu top s.val := by
  have h := source_lower_strip_coefficient_identity hd (s.previous hi) top s.val
    (s.canRaiseSet hi) (s.interlaces hi) (by rw [s.raiseSet_previous hi]; exact hi)
  rw [s.raiseSet_previous hi] at h
  have hp := mul_pos (stripHookProduct_pos hd (s.previous hi) s.val (s.canRaiseSet hi))
    (branchingProduct_pos hd (s.previous hi).property (s.interlaces hi))
  rw [h] at hp
  exact (mul_pos_iff_of_pos_left (branchingProduct_pos hd mu.property hi)).mp hp

theorem lowerStripKernelTerm_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin n)) :
    0 < lowerStripKernelTerm delta mu top s ↔ ∀ k ∈ s, top.val k.succ < mu.val k := by
  constructor
  · intro hp
    exact lowerStripKernelTerm_support_of_ne_zero delta mu top hi s hp.ne'
  · intro h
    exact lowerStripKernelTerm_pos_of_supported hd mu top hi ⟨s, rfl, h⟩

theorem source_lower_strip_sum_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    (∑ s : LowerStripIndex mu top r, stripHookProduct delta (s.previous hi) s.val *
      branchingProduct delta (s.previous hi).val top.val) =
      branchingProduct delta mu.val top.val *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, lowerStripKernelTerm delta mu top s := by
  have heq : (∑ s : LowerStripIndex mu top r, lowerStripKernelTerm delta mu top s.val) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, lowerStripKernelTerm delta mu top s := by
    apply Finset.sum_bij_ne_zero (fun s _ _ => s.val)
    · intro s _ _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property.1⟩
    · intro a _ _ b _ _ hab
      exact Subtype.ext hab
    · intro s hs hne
      have hsup := lowerStripKernelTerm_support_of_ne_zero delta mu top hi s hne
      exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2, hsup⟩, Finset.mem_univ _, hne, rfl⟩
    · intro s _ _
      rfl
  calc
    _ = ∑ s : LowerStripIndex mu top r,
        branchingProduct delta mu.val top.val * lowerStripKernelTerm delta mu top s.val := by
      apply Finset.sum_congr rfl
      intro s _
      have h := source_lower_strip_coefficient_identity hd (s.previous hi) top s.val
        (s.canRaiseSet hi) (s.interlaces hi) (by rw [s.raiseSet_previous hi]; exact hi)
      rwa [s.raiseSet_previous hi] at h
    _ = _ := by rw [← Finset.mul_sum, heq]

end CBetaE

end
