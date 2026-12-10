/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSpectralNodes
import Mathlib.Tactic.Push

/-! # Support of the spectral raising weights

The rational raising weights vanish exactly at indices where adding one box
would violate the source signature order. These are statements about the
explicit node products, not an assumed Jack multiplication formula.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace Signature

/-- An index at which increasing one part preserves the decreasing order. -/
def CanRaise {n : ℕ} (top : Signature n) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → top.val i < top.val j

/-- Increase the part at an addable corner by exactly one. -/
def raise {n : ℕ} (top : Signature n) (i : Fin n) (hi : top.CanRaise i) : Signature n :=
  ⟨fun j => top.val j + if j = i then 1 else 0, by
    intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b; exact le_refl _
      · simpa [hb] using
          (top.property hab).trans (Nat.le_succ _)
    · by_cases hb : b = i
      · subst b
        simpa [ha] using
          hi a (lt_of_le_of_ne hab ha)
      · simpa [ha, hb] using top.property hab⟩

@[simp]
theorem raise_val {n : ℕ} (top : Signature n) (i : Fin n) (hi : top.CanRaise i)
    (j : Fin n) : (top.raise i hi).val j = top.val j + if j = i then 1 else 0 := rfl

theorem rowSum_raise {n : ℕ} (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    rowSum (top.raise i hi).val = rowSum top.val + 1 := by
  simp [rowSum, raise, Finset.sum_add_distrib]

end Signature

/-- A strict inequality of parts makes the spectral gap strictly larger than delta. -/
theorem signatureSpectralNode_gap_strict {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) {i j : Fin n} (hij : i < j) (hpart : top.val j < top.val i) :
    delta < signatureSpectralNode delta top i - signatureSpectralNode delta top j := by
  have hval : (top.val j : ℝ) < top.val i := by exact_mod_cast hpart
  have hr : (n - 1 - j.val : ℕ) + 1 ≤ n - 1 - i.val := by omega
  have hrR : ((n - 1 - j.val : ℕ) : ℝ) + 1 ≤ ((n - 1 - i.val : ℕ) : ℝ) := by
    exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_left hrR hd.le
  unfold signatureSpectralNode
  nlinarith only [hval, hm]

theorem spectralRaiseWeight_pos_of_canRaise {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) (hi : top.CanRaise i) :
    0 < spectralRaiseWeight delta top i := by
  apply Finset.prod_pos
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with hji | hij
  · have h := signatureSpectralNode_gap_strict hd top hji (hi j hji)
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h := signatureSpectralNode_gap hd top hij
    exact div_pos (by linarith) (by linarith)

/-- A forbidden corner has an equal immediately preceding part. Its factor is zero. -/
theorem spectralRaiseWeight_eq_zero_of_not_canRaise {n : ℕ} {delta : ℝ}
    (top : Signature n) (i : Fin n) (hi : ¬ top.CanRaise i) :
    spectralRaiseWeight delta top i = 0 := by
  simp only [Signature.CanRaise] at hi
  push Not at hi
  obtain ⟨j, hji, hpart⟩ := hi
  have hjval : top.val j = top.val i := le_antisymm hpart
    (top.property hji.le)
  let p : Fin n := ⟨i.val - 1, by omega⟩
  have hp : p < i := by dsimp [p]; exact_mod_cast (show i.val - 1 < i.val by omega)
  have hjp : j ≤ p := by dsimp [p]; exact_mod_cast (show j.val ≤ i.val - 1 by omega)
  have hpval : top.val p = top.val i := le_antisymm
    ((top.property hjp).trans hjval.le) (top.property hp.le)
  have hr : n - 1 - p.val = (n - 1 - i.val) + 1 := by dsimp [p]; omega
  have hnode : signatureSpectralNode delta top p =
      signatureSpectralNode delta top i + delta := by
    simp only [signatureSpectralNode, hpval, hr, Nat.cast_add, Nat.cast_one]
    ring
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne_of_lt hp, Finset.mem_univ p⟩)
  rw [hnode]
  have hz : signatureSpectralNode delta top i -
      (signatureSpectralNode delta top i + delta) + delta = 0 := by ring
  rw [hz, zero_div]

/-- The support is exactly the source addable-corner condition, for every rank. -/
theorem spectralRaiseWeight_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) :
    0 < spectralRaiseWeight delta top i ↔ top.CanRaise i := by
  constructor
  · intro hw
    by_contra hi
    rw [spectralRaiseWeight_eq_zero_of_not_canRaise top i hi] at hw
    exact lt_irrefl _ hw
  · exact spectralRaiseWeight_pos_of_canRaise hd top i

theorem spectralRaiseWeight_eq_zero_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) :
    spectralRaiseWeight delta top i = 0 ↔ ¬ top.CanRaise i := by
  constructor
  · intro hw hi
    have hp := spectralRaiseWeight_pos_of_canRaise hd top i hi
    rw [hw] at hp
    exact lt_irrefl _ hp
  · exact spectralRaiseWeight_eq_zero_of_not_canRaise top i

/-- Removing forbidden indices leaves the exact total raising mass n. -/
theorem sum_spectralRaiseWeight_addable {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    (∑ i ∈ Finset.univ.filter top.CanRaise, spectralRaiseWeight delta top i) = n := by
  rw [← sum_spectralRaiseWeight hd top]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  exact spectralRaiseWeight_eq_zero_of_not_canRaise top i
    (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)

end CBetaE

end
