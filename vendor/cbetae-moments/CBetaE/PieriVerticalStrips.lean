/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSubsetWeights
public import CBetaE.PieriAddableCorners

/-! # Support and normalisation of all vertical-strip spectral weights

The literal rational products have support exactly on valid simultaneous
one-box increments of source signatures. Their mass at each strip size is
the binomial coefficient. The Jack multiplication identity is not assumed.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace Signature

/-- A subset describes a valid vertical strip exactly when its increment is a signature. -/
def CanRaiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n)) : Prop :=
  Antitone (fun i => top.val i + if i ∈ s then 1 else 0)

/-- Add one box to each of the specified parts of a source signature. -/
def raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) : Signature n :=
  ⟨fun i => top.val i + if i ∈ s then 1 else 0, hs⟩

@[simp]
theorem raiseSet_val {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (i : Fin n) :
    (top.raiseSet s hs).val i = top.val i + if i ∈ s then 1 else 0 := rfl

theorem rowSum_raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) : rowSum (top.raiseSet s hs).val = rowSum top.val + s.card := by
  simp [rowSum, raiseSet, Finset.sum_add_distrib]

end Signature

/-- The simultaneous source spectral product, written for every subset. -/
noncomputable def spectralStripWeight {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) : ℝ := nodeSubsetWeight delta (signatureSpectralNode delta top) s

theorem spectralStripWeight_nonneg {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) : 0 ≤ spectralStripWeight delta top s := by
  apply Finset.prod_nonneg
  intro i hi
  apply Finset.prod_nonneg
  intro j hj
  have hne : j ≠ i := by
    intro he
    subst j
    exact (Finset.mem_sdiff.mp hj).2 hi
  rcases lt_or_gt_of_ne hne with hji | hij
  · have h := signatureSpectralNode_gap hd top hji
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have h := signatureSpectralNode_gap hd top hij
    exact div_nonneg (by linarith) (by linarith)

theorem spectralStripWeight_pos_of_canRaiseSet {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s) :
    0 < spectralStripWeight delta top s := by
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  have hjs : j ∉ s := (Finset.mem_sdiff.mp hj).2
  have hne : j ≠ i := by intro he; subst j; exact hjs hi
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hpart : top.val i < top.val j := by
      have h := hs hji.le
      simpa [hi, hjs] using h
    have h := signatureSpectralNode_gap_strict hd top hji hpart
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h := signatureSpectralNode_gap hd top hij
    exact div_pos (by linarith) (by linarith)

/-- An invalid strip has an adjacent equal-part obstruction, giving a zero factor.
No positive-parameter hypothesis is required for this algebraic vanishing. -/
theorem spectralStripWeight_eq_zero_of_not_canRaiseSet {n : ℕ} {delta : ℝ}
    (top : Signature n) (s : Finset (Fin n)) (hs : ¬ top.CanRaiseSet s) :
    spectralStripWeight delta top s = 0 := by
  cases n with
  | zero =>
    exact False.elim (hs (fun i => Fin.elim0 i))
  | succ n =>
    have hn : ¬ ∀ i : Fin n,
        (top.val i.succ + if i.succ ∈ s then 1 else 0) ≤
          (top.val i.castSucc + if i.castSucc ∈ s then 1 else 0) := by
      simpa only [Signature.CanRaiseSet, Fin.antitone_iff_succ_le] using hs
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have horder := top.property (show i.castSucc ≤ i.succ by exact_mod_cast Nat.le_succ i.val)
    have hlow : i.succ ∈ s := by
      by_contra h
      simp only [h, ite_false, Nat.add_zero] at hi
      split_ifs at hi <;> omega
    have hupp : i.castSucc ∉ s := by
      intro h
      simp only [h, hlow, ite_true] at hi
      omega
    have hval : top.val i.castSucc = top.val i.succ := by
      simp only [hlow, hupp, ite_true, ite_false, Nat.add_zero] at hi
      omega
    have hr : (n + 1 - 1 - i.castSucc.val) = (n + 1 - 1 - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hnode : signatureSpectralNode delta top i.castSucc =
        signatureSpectralNode delta top i.succ + delta := by
      simp only [signatureSpectralNode, hval, hr, Nat.cast_add, Nat.cast_one]
      ring
    apply Finset.prod_eq_zero hlow
    apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hupp⟩)
    rw [hnode]
    have hz : signatureSpectralNode delta top i.succ -
        (signatureSpectralNode delta top i.succ + delta) + delta = 0 := by ring
    rw [hz, zero_div]

theorem spectralStripWeight_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) :
    0 < spectralStripWeight delta top s ↔ top.CanRaiseSet s := by
  constructor
  · intro hw
    by_contra hs
    rw [spectralStripWeight_eq_zero_of_not_canRaiseSet top s hs] at hw
    exact lt_irrefl _ hw
  · exact spectralStripWeight_pos_of_canRaiseSet hd top s

theorem spectralStripWeight_eq_zero_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) :
    spectralStripWeight delta top s = 0 ↔ ¬ top.CanRaiseSet s := by
  constructor
  · intro hw hs
    have hp := spectralStripWeight_pos_of_canRaiseSet hd top s hs
    rw [hw] at hp
    exact lt_irrefl _ hp
  · exact spectralStripWeight_eq_zero_of_not_canRaiseSet top s

theorem sum_spectralStripWeight {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      spectralStripWeight delta top s) = (n.choose r : ℝ) :=
  sum_nodeSubsetWeight delta (signatureSpectralNode delta top)
    (signatureSpectralNode_strictAnti hd top).injective r

/-- The mass is exactly binomial even when restricted to valid source strips. -/
theorem sum_spectralStripWeight_valid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (r : ℕ) :
    (∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter top.CanRaiseSet,
      spectralStripWeight delta top s) = (n.choose r : ℝ) := by
  rw [← sum_spectralStripWeight hd top r]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hbad
  exact spectralStripWeight_eq_zero_of_not_canRaiseSet top s (by
    simpa only [Finset.mem_filter, hs, true_and] using hbad)

end CBetaE

end
