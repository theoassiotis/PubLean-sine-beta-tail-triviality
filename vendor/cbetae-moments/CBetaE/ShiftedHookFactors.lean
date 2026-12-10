/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedGridSupport
public import CBetaE.GammaRatios
public import CBetaE.PieriLowerStripProducts

/-! # Positive interpolation normalization and its exact pair factors -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def shiftedHookPair {n : ℕ} (delta : ℝ) (top : Signature n) (i j : Fin n) : ℝ :=
  rising (1 + delta * (j.val - i.val - 1 : ℕ)) (top.val i - top.val j) /
    rising (1 + delta * (j.val - i.val : ℕ)) (top.val i - top.val j)

noncomputable def shiftedHookRowProduct {n : ℕ} (delta : ℝ) (top : Signature n) : ℝ :=
  ∏ i, rising (1 + delta * (n - 1 - i.val : ℕ)) (top.val i)

/-- A positive row-product form of the interpolation hook normalization. -/
noncomputable def shiftedHookNormalization {n : ℕ} (delta : ℝ) (top : Signature n) : ℝ :=
  shiftedHookRowProduct delta top * ∏ i, ∏ j, if i ≤ j then shiftedHookPair delta top i j else 1

theorem shiftedHookPair_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) (i j : Fin n) :
    0 < shiftedHookPair delta top i j := by
  exact div_pos (rising_pos (by positivity) _) (rising_pos (by positivity) _)

theorem shiftedHookNormalization_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    0 < shiftedHookNormalization delta top := by
  apply mul_pos
  · apply prod_pos
    intro i _
    exact rising_pos (by positivity) _
  · apply prod_pos
    intro i _
    apply prod_pos
    intro j _
    split_ifs
    · exact shiftedHookPair_pos hd top i j
    · exact zero_lt_one

theorem shiftedHookNormalization_zero (delta : ℝ) (n : ℕ) :
    shiftedHookNormalization delta (constantSignature n 0) = 1 := by
  simp only [shiftedHookNormalization, shiftedHookRowProduct, shiftedHookPair, constantSignature,
    Nat.sub_self, rising_zero, div_self one_ne_zero, ite_self, prod_const_one, mul_one]

theorem rising_ratio_succ (a b : ℝ) (k : ℕ) :
    rising a (k + 1) / rising b (k + 1) =
      (rising a k / rising b k) * ((a + k) / (b + k)) := by
  rw [rising_succ, rising_succ]
  rw [mul_div_mul_comm]

theorem rising_ratio_pred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 0 < k) :
    rising a (k - 1) / rising b (k - 1) =
      (rising a k / rising b k) * ((b + k - 1) / (a + k - 1)) := by
  have hstep := rising_ratio_succ a b (k - 1)
  rw [Nat.sub_add_cancel hk] at hstep
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hcast] at hstep
  have he (u : ℝ) : u + ((k : ℝ) - 1) = u + k - 1 := by ring
  simp only [he] at hstep
  have hpa : 0 < a + k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpb : 0 < b + k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hstep]
  field_simp [hpa.ne', hpb.ne', (rising_pos hb (k - 1)).ne']

theorem shiftedHookRowProduct_raiseSet {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) (hs : top.CanRaiseSet s) :
    shiftedHookRowProduct delta (top.raiseSet s hs) =
      shiftedHookRowProduct delta top * ∏ i ∈ s, signatureSpectralNode delta (top.raiseSet s hs) i := by
  have hrow (i : Fin n) :
      rising (1 + delta * (n - 1 - i.val : ℕ)) ((top.raiseSet s hs).val i) =
        rising (1 + delta * (n - 1 - i.val : ℕ)) (top.val i) *
          (if i ∈ s then signatureSpectralNode delta (top.raiseSet s hs) i else 1) := by
    by_cases hi : i ∈ s
    · simp only [Signature.raiseSet_val, hi, ite_true, rising_succ, signatureSpectralNode,
        Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    · simp only [Signature.raiseSet_val, hi, ite_false, Nat.add_zero, mul_one]
  unfold shiftedHookRowProduct
  simp_rw [hrow]
  rw [prod_mul_distrib, prod_ite_mem, univ_inter]

theorem shiftedHookPair_raiseSet {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n)
    (s : Finset (Fin n)) (hs : top.CanRaiseSet s) (i j : Fin n) (hij : i ≤ j) :
    shiftedHookPair delta (top.raiseSet s hs) i j * stripPairHook delta (signatureSpectralNode delta top) s i j =
      shiftedHookPair delta top i j * stripPairKernel (-delta) (signatureSpectralNode delta (top.raiseSet s hs)) s i j := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · subst j
    by_cases hi : i ∈ s <;> simp [shiftedHookPair, stripPairHook, stripPairKernel, hi]
  let k := top.val i - top.val j
  let a : ℝ := 1 + delta * (j.val - i.val - 1 : ℕ)
  let b : ℝ := 1 + delta * (j.val - i.val : ℕ)
  let q := signatureSpectralNode delta top i - signatureSpectralNode delta top j
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hanti := top.property hij
  have hidx : i.val < j.val := hlt
  have hq : b + k - 1 = q := by
    dsimp only [b, k, q]
    rw [signatureSpectralNode_sub, Nat.cast_sub hanti, Nat.cast_sub hij]
    ring
  have hab : a = b - delta := by
    dsimp only [a, b]
    rw [Nat.cast_sub (show 1 ≤ j.val - i.val by omega), Nat.cast_one]
    ring
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp only [shiftedHookPair, Signature.raiseSet_val, hi, hj, ite_true, Nat.add_sub_add_right,
        stripPairHook, not_true_eq_false, false_and, ite_false, stripPairKernel, and_false, mul_one]
    · have hgap : (top.raiseSet s hs).val i - (top.raiseSet s hs).val j = k + 1 := by
        simp only [Signature.raiseSet_val, hi, hj, ite_true, ite_false, Nat.add_zero]
        dsimp only [k]
        omega
      have hr : shiftedHookPair delta (top.raiseSet s hs) i j = shiftedHookPair delta top i j * ((q + 1 - delta) / (q + 1)) := by
        change rising a ((top.raiseSet s hs).val i - (top.raiseSet s hs).val j) /
          rising b ((top.raiseSet s hs).val i - (top.raiseSet s hs).val j) = _
        rw [hgap, rising_ratio_succ]
        change (rising a k / rising b k) * ((a + k) / (b + k)) =
          (rising a k / rising b k) * ((q + 1 - delta) / (q + 1))
        rw [hab]
        congr 2 <;> linarith only [hq]
      rw [hr]
      simp only [stripPairHook, hi, hj, not_true_eq_false, ite_false, mul_one,
        stripPairKernel, not_false_eq_true, and_self, ite_true, signatureSpectralNode_raiseSet, add_zero]
      change _ * ((q + 1 - delta) / (q + 1)) = _ * _
      congr 1
      congr 1 <;> dsimp only [q] <;> ring
  · by_cases hj : j ∈ s
    · have hgt : 1 + delta ≤ q := signatureSpectralNode_strip_gap hd top s hs hlt hi hj
      have hk : 0 < k := by
        have h := hs hij
        simp only [hi, hj, ite_true, ite_false, Nat.add_zero] at h
        dsimp only [k]
        omega
      have hgap : (top.raiseSet s hs).val i - (top.raiseSet s hs).val j = k - 1 := by
        simp only [Signature.raiseSet_val, hi, hj, ite_true, ite_false, Nat.add_zero]
        dsimp only [k]
        omega
      have hr : shiftedHookPair delta (top.raiseSet s hs) i j = shiftedHookPair delta top i j * (q / (q - delta)) := by
        change rising a ((top.raiseSet s hs).val i - (top.raiseSet s hs).val j) /
          rising b ((top.raiseSet s hs).val i - (top.raiseSet s hs).val j) = _
        rw [hgap, rising_ratio_pred ha hb hk]
        change (rising a k / rising b k) * ((b + k - 1) / (a + k - 1)) =
          (rising a k / rising b k) * (q / (q - delta))
        rw [hq, hab]
        congr 2
        linarith only [hq]
      rw [hr]
      simp only [stripPairHook, hi, hj, not_false_eq_true, and_self, ite_true,
        stripPairKernel, false_and, ite_false, one_mul, signatureSpectralNode_raiseSet, add_zero]
      change (_ * (q / (q - delta))) * (((q - delta) * (q + delta - 1)) / (q * (q - 1))) =
        _ * ((signatureSpectralNode delta top j + 1 - signatureSpectralNode delta top i + -delta) /
          (signatureSpectralNode delta top j + 1 - signatureSpectralNode delta top i))
      have hq0 : q ≠ 0 := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      have hqd : q - delta ≠ 0 := by linarith
      have hneg : signatureSpectralNode delta top j + 1 - signatureSpectralNode delta top i = 1 - q := by dsimp [q]; ring
      rw [hneg]
      field_simp [hq0, hq1, hqd, show 1 - q ≠ 0 by linarith]
      ring
    · simp only [shiftedHookPair, Signature.raiseSet_val, hi, hj, ite_false, Nat.add_zero,
        stripPairHook, and_false, ite_false, stripPairKernel, false_and, mul_one]

end CBetaE

end
