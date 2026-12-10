/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedSourceNormalization

/-! # Source strip coefficients extended by zero off their genuine domains

The definitions are the literal hook-weighted source products on valid
signature/interlacing moves and zero elsewhere. Finite subset sums are
identified exactly with the existing supported source sums.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def topStripSourceCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1))) : ℝ :=
  if hs : top.CanRaiseSet s then
    if Interlaces mu.val (top.raiseSet s hs).val then
      stripHookProduct delta top s * branchingProduct delta mu.val (top.raiseSet s hs).val
    else 0
  else 0

noncomputable def lowerStripSourceCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n)) : ℝ :=
  if _hp : ∀ k ∈ s, 0 < mu.val k then
    if ho : Antitone (fun k => mu.val k - if k ∈ s then 1 else 0) then
      if Interlaces (fun k => mu.val k - if k ∈ s then 1 else 0) top.val then
        stripHookProduct delta ⟨fun k => mu.val k - if k ∈ s then 1 else 0, ho⟩ s *
          branchingProduct delta (fun k => mu.val k - if k ∈ s then 1 else 0) top.val
      else 0
    else 0
  else 0

theorem topStripSourceCoefficient_of_supported {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hs : top.CanRaiseSet s) (hi : Interlaces mu.val (top.raiseSet s hs).val) :
    topStripSourceCoefficient delta mu top s =
      stripHookProduct delta top s * branchingProduct delta mu.val (top.raiseSet s hs).val := by
  simp only [topStripSourceCoefficient, hs, hi, dite_true, ite_true]

theorem topStripSourceCoefficient_support_of_ne_zero {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hne : topStripSourceCoefficient delta mu top s ≠ 0) :
    ∃ hs : top.CanRaiseSet s, Interlaces mu.val (top.raiseSet s hs).val := by
  unfold topStripSourceCoefficient at hne
  split_ifs at hne with hs hi <;> try exact False.elim (hne rfl)
  exact ⟨hs, hi⟩

theorem lowerStripSourceCoefficient_of_predecessor {n r : ℕ} (delta : ℝ)
    {mu : Signature n} {top : Signature (n + 1)} (s : LowerPredecessorStripIndex mu top r) :
    lowerStripSourceCoefficient delta mu top s.val =
      stripHookProduct delta s.previous s.val * branchingProduct delta s.previous.val top.val := by
  rw [lowerStripSourceCoefficient, dite_eq_left s.property.2.1, dite_eq_left s.property.2.2.1,
    ite_eq_left s.property.2.2.2]
  rfl

theorem lowerStripSourceCoefficient_support_of_ne_zero {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n))
    (hne : lowerStripSourceCoefficient delta mu top s ≠ 0) :
    ∃ a : LowerPredecessorStripIndex mu top s.card, a.val = s := by
  unfold lowerStripSourceCoefficient at hne
  split_ifs at hne with hp ho hi <;> try exact False.elim (hne rfl)
  exact ⟨⟨s, rfl, hp, ho, hi⟩, rfl⟩

theorem sum_topStripSourceCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard r, topStripSourceCoefficient delta mu top s) =
    ∑ s : TopStripIndex mu top r, stripHookProduct delta top s.val * branchingProduct delta mu.val s.raised.val := by
  symm
  apply Finset.sum_bij_ne_zero (fun s _ _ => s.val)
  · intro s _ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property.1⟩
  · intro a _ _ b _ _ hab
    exact Subtype.ext hab
  · intro s hs hne
    obtain ⟨hcan, hi⟩ := topStripSourceCoefficient_support_of_ne_zero delta mu top s hne
    let a : TopStripIndex mu top r := ⟨s, (Finset.mem_powersetCard.mp hs).2, hcan, hi⟩
    refine ⟨a, Finset.mem_univ _, ?_, rfl⟩
    change stripHookProduct delta top s * branchingProduct delta mu.val (top.raiseSet s hcan).val ≠ 0
    rwa [topStripSourceCoefficient_of_supported delta mu top s hcan hi] at hne
  · intro s _ _
    exact (topStripSourceCoefficient_of_supported delta mu top s.val s.property.2.1 s.interlaces).symm

theorem sum_lowerStripSourceCoefficient {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, lowerStripSourceCoefficient delta mu top s) =
    ∑ s : LowerPredecessorStripIndex mu top r,
      stripHookProduct delta s.previous s.val * branchingProduct delta s.previous.val top.val := by
  symm
  apply Finset.sum_bij_ne_zero (fun s _ _ => s.val)
  · intro s _ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property.1⟩
  · intro a _ _ b _ _ hab
    exact Subtype.ext hab
  · intro s hs hne
    obtain ⟨a, ha⟩ := lowerStripSourceCoefficient_support_of_ne_zero delta mu top s hne
    have hcard := (Finset.mem_powersetCard.mp hs).2
    let b : LowerPredecessorStripIndex mu top r := ⟨a.val, by rw [ha]; exact hcard, a.property.2⟩
    refine ⟨b, Finset.mem_univ _, ?_, ha⟩
    rw [← lowerStripSourceCoefficient_of_predecessor delta b]
    simpa only [show b.val = s from ha] using hne
  · intro s _ _
    exact (lowerStripSourceCoefficient_of_predecessor delta s).symm

end CBetaE

end
