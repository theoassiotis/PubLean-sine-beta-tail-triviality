/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriVerticalStrips
public import CBetaE.PieriTopCoefficientBridge

/-! # Monic hook coefficients for arbitrary vertical strips

Only pairs consisting of an unchanged upper part and an increased lower
part contribute. The products agree with the checked one-box coefficient.
These definitions do not assume the polynomial elementary Pieri theorem.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def stripHookProduct {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) : ℝ :=
  let x := signatureSpectralNode delta top
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ i ∉ s ∧ j ∈ s then
    ((x i - x j - delta) * (x i - x j + delta - 1)) /
      ((x i - x j) * (x i - x j - 1)) else 1

theorem signatureSpectralNode_strip_gap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s)
    {i j : Fin n} (hij : i < j) (hi : i ∉ s) (hj : j ∈ s) :
    1 + delta ≤ signatureSpectralNode delta top i - signatureSpectralNode delta top j := by
  have hpart : top.val j + 1 ≤ top.val i := by
    simpa only [hi, hj, ite_false, ite_true, Nat.add_zero] using hs hij.le
  have hpartR : (top.val j : ℝ) + 1 ≤ top.val i := by exact_mod_cast hpart
  have hidx : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show i.val < j.val from hij))
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ (j.val : ℝ) - i.val by linarith) hd.le
  rw [signatureSpectralNode_sub]
  linarith only [hpartR, hm]

theorem stripHookProduct_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s) :
    0 < stripHookProduct delta top s := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with h
  · have hg := signatureSpectralNode_strip_gap hd top s hs h.1 h.2.1 h.2.2
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · exact zero_lt_one

@[simp]
theorem stripHookProduct_empty {n : ℕ} (delta : ℝ) (top : Signature n) :
    stripHookProduct delta top ∅ = 1 := by simp [stripHookProduct]

@[simp]
theorem stripHookProduct_univ {n : ℕ} (delta : ℝ) (top : Signature n) :
    stripHookProduct delta top Finset.univ = 1 := by simp [stripHookProduct]

theorem stripHookProduct_singleton {n : ℕ} (delta : ℝ) (top : Signature n) (k : Fin n) :
    stripHookProduct delta top {k} = oneBoxHookProduct delta top k := by
  unfold stripHookProduct oneBoxHookProduct
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ j : Fin n, if j = k then
        (if i < k then
          ((signatureSpectralNode delta top i - signatureSpectralNode delta top k - delta) *
            (signatureSpectralNode delta top i - signatureSpectralNode delta top k + delta - 1)) /
          ((signatureSpectralNode delta top i - signatureSpectralNode delta top k) *
            (signatureSpectralNode delta top i - signatureSpectralNode delta top k - 1)) else 1)
        else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j
        by_cases hi : i < k
        · simp [hi, ne_of_lt hi]
        · simp [hi]
      · simp [hj]
    _ = _ := Fintype.prod_ite_eq' k _

end CBetaE

end
