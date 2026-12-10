/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopStripBridge

/-! # Exact support and full top-strip sums

Every forbidden simultaneous increment has a literal zero cross factor.
The supported source sum therefore equals the unrestricted rational subset
sum in every degree, including all collision parameters and empty ranks.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem topStripKernelTerm_eq_zero_of_wall {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (j : Fin n) (hj : j.succ ∈ s) (hpart : mu.val j = top.val j.succ) :
    topStripKernelTerm delta mu top s = 0 := by
  have hnode : signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu j = 0 := by
    rw [signatureSpectralNode_cross_sub, hpart]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_self]
    ring
  unfold topStripKernelTerm
  have hz : (∏ k ∈ s, ∏ l : Fin n, topStripCrossFactor delta mu top k l) = 0 := by
    apply Finset.prod_eq_zero hj
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold topStripCrossFactor
    rw [hnode, zero_div]
  rw [hz, mul_zero]

theorem topStripKernelTerm_support_of_ne_zero {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin (n + 1))) (hne : topStripKernelTerm delta mu top s ≠ 0) :
    top.CanRaiseSet s ∧ Interlaces mu.val (fun k => top.val k + if k ∈ s then 1 else 0) := by
  have hinter : Interlaces mu.val (fun k => top.val k + if k ∈ s then 1 else 0) := by
    intro j
    constructor
    · by_cases hj : j.succ ∈ s
      · have hneq : mu.val j ≠ top.val j.succ := by
          intro h
          exact hne (topStripKernelTerm_eq_zero_of_wall delta mu top s j hj h)
        have h := (hi j).1
        simp only [hj, ite_true]
        omega
      · simpa only [hj, ite_false, Nat.add_zero] using (hi j).1
    · have h := (hi j).2
      change mu.val j ≤ top.val j.castSucc + if j.castSucc ∈ s then 1 else 0
      split_ifs <;> omega
  refine ⟨?_, hinter⟩
  apply Fin.antitone_iff_succ_le.mpr
  intro j
  exact (hinter j).1.trans (hinter j).2

theorem topStripKernelTerm_eq_zero_of_not_supported {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin (n + 1)))
    (hbad : ¬ (top.CanRaiseSet s ∧ Interlaces mu.val (fun k => top.val k + if k ∈ s then 1 else 0))) :
    topStripKernelTerm delta mu top s = 0 := by
  by_contra hne
  exact hbad (topStripKernelTerm_support_of_ne_zero delta mu top hi s hne)

def TopStripIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :=
  {s : Finset (Fin (n + 1)) // s.card = r ∧ top.CanRaiseSet s ∧
    Interlaces mu.val (fun k => top.val k + if k ∈ s then 1 else 0)}

namespace TopStripIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Finite (TopStripIndex mu top r) := by unfold TopStripIndex; infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    Fintype (TopStripIndex mu top r) := Fintype.ofFinite _

def raised {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : TopStripIndex mu top r) : Signature (n + 1) := top.raiseSet s.val s.property.2.1

theorem interlaces {n r : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (s : TopStripIndex mu top r) : Interlaces mu.val s.raised.val := s.property.2.2

end TopStripIndex

theorem topStripKernelTerm_pos_of_supported {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin (n + 1))) (hs : top.CanRaiseSet s)
    (hi' : Interlaces mu.val (top.raiseSet s hs).val) :
    0 < topStripKernelTerm delta mu top s := by
  have h := source_top_strip_coefficient_identity hd mu top s hs hi hi'
  have hp := mul_pos (stripHookProduct_pos hd top s hs) (branchingProduct_pos hd mu.property hi')
  rw [h] at hp
  exact (mul_pos_iff_of_pos_left (branchingProduct_pos hd mu.property hi)).mp hp

theorem topStripKernelTerm_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (s : Finset (Fin (n + 1))) :
    0 < topStripKernelTerm delta mu top s ↔
      top.CanRaiseSet s ∧ Interlaces mu.val (fun k => top.val k + if k ∈ s then 1 else 0) := by
  constructor
  · intro hp
    exact topStripKernelTerm_support_of_ne_zero delta mu top hi s hp.ne'
  · intro h
    exact topStripKernelTerm_pos_of_supported hd mu top hi s h.1 h.2

theorem source_top_strip_sum_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    (∑ s : TopStripIndex mu top r, stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
      branchingProduct delta mu.val top.val *
        ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard r, topStripKernelTerm delta mu top s := by
  have heq : (∑ s : TopStripIndex mu top r, topStripKernelTerm delta mu top s.val) =
      ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard r, topStripKernelTerm delta mu top s := by
    apply Finset.sum_bij_ne_zero (fun s _ _ => s.val)
    · intro s _ _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property.1⟩
    · intro a _ _ b _ _ hab
      exact Subtype.ext hab
    · intro s hs hne
      have hsup := topStripKernelTerm_support_of_ne_zero delta mu top hi s hne
      exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2, hsup⟩, Finset.mem_univ _, hne, rfl⟩
    · intro s _ _
      rfl
  calc
    _ = ∑ s : TopStripIndex mu top r,
        branchingProduct delta mu.val top.val * topStripKernelTerm delta mu top s.val := by
      apply Finset.sum_congr rfl
      intro s _
      exact source_top_strip_coefficient_identity hd mu top s.val s.property.2.1 hi s.interlaces
    _ = _ := by rw [← Finset.mul_sum, heq]

end CBetaE

end
