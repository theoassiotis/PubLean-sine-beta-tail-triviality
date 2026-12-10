/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripHooks
public import CBetaE.PieriTopDoubleShift

/-! # Pairwise hook matching for arbitrary top-row strips

All four choices of the two top endpoints are handled directly. In the
two-selected case the interaction cancels; in the lower-selected case the
strip hook converts the source ratio into the rational subset interaction.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def stripPairHook {m : ℕ} (delta : ℝ) (x : Fin m → ℝ)
    (s : Finset (Fin m)) (a b : Fin m) : ℝ :=
  if a ∉ s ∧ b ∈ s then
    ((x a - x b - delta) * (x a - x b + delta - 1)) /
      ((x a - x b) * (x a - x b - 1)) else 1

noncomputable def stripPairKernel {m : ℕ} (theta : ℝ) (x : Fin m → ℝ)
    (s : Finset (Fin m)) (a b : Fin m) : ℝ :=
  (if a ∈ s ∧ b ∉ s then (x a - x b + theta) / (x a - x b) else 1) *
    (if b ∈ s ∧ a ∉ s then (x b - x a + theta) / (x b - x a) else 1)

noncomputable def topStripCrossFactor {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1)) (l : Fin n) : ℝ :=
  (signatureSpectralNode delta top k - signatureSpectralNode delta mu l) /
    (signatureSpectralNode delta top k - signatureSpectralNode delta mu l + 1 - delta)

theorem branchFactor_top_strip_hook {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hs : top.CanRaiseSet s) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces mu.val (top.raiseSet s hs).val) (i j : Fin n) (hij : i ≤ j) :
    let x := signatureSpectralNode delta top
    branchFactor delta ((top.raiseSet s hs).val i.castSucc) (mu.val i) (mu.val j)
        ((top.raiseSet s hs).val j.succ) (j.val - i.val) * stripPairHook delta x s i.castSucc j.succ =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ) (j.val - i.val) *
        ((if i.castSucc ∈ s then topStripCrossFactor delta mu top i.castSucc j else 1) *
          (if j.succ ∈ s then topStripCrossFactor delta mu top j.succ i else 1)) *
        stripPairKernel (1 - delta) x s i.castSucc j.succ := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  have hjstrict (hj : j.succ ∈ s) : top.val j.succ < mu.val j := by
    have h := (hi' j).1
    simp only [Signature.raiseSet_val, hj, ite_true] at h
    omega
  by_cases ha : i.castSucc ∈ s <;> by_cases hb : j.succ ∈ s
  · simp only [Signature.raiseSet_val, ha, hb, ite_true, stripPairHook, not_true_eq_false,
      false_and, ite_false, mul_one, stripPairKernel, and_false, topStripCrossFactor]
    rw [branchFactor_raise_ad_spectral hd mu top hi i j hij (hjstrict hb)]
    ring
  · simp only [Signature.raiseSet_val, ha, hb, ite_true, ite_false, Nat.add_zero,
      stripPairHook, not_true_eq_false, mul_one, stripPairKernel,
      not_false_eq_true, and_self, topStripCrossFactor]
    rw [branchFactor_raise_a_spectral hd mu top hi i j hij]
    have he : x i.castSucc - x j.succ + 1 - delta = x i.castSucc - x j.succ + (1 - delta) := by ring
    dsimp only [x] at he
    rw [he, mul_assoc, div_mul_div_comm]
    ring
  · have hj := hjstrict hb
    have hgap : 1 + delta ≤ x i.castSucc - x j.succ := by
      have hp : top.val j.succ + 1 ≤ top.val i.castSucc :=
        (Nat.succ_le_of_lt hj).trans ((mu.property hij).trans (hi i).2)
      have hpR : (top.val j.succ : ℝ) + 1 ≤ top.val i.castSucc := by exact_mod_cast hp
      have hidx : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ (j.val : ℝ) + 1 - i.val by linarith) hd.le
      dsimp only [x]
      rw [signatureSpectralNode_sub]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith
    simp only [Signature.raiseSet_val, ha, hb, ite_false, ite_true, Nat.add_zero,
      stripPairHook, not_false_eq_true, and_self, stripPairKernel, false_and,
      one_mul, topStripCrossFactor]
    rw [branchFactor_raise_d_spectral hd mu top hi i j hij hj]
    change _ * (((y i - x j.succ) * (x i.castSucc - x j.succ - 1)) /
      ((y i - x j.succ + delta - 1) * (x i.castSucc - x j.succ - delta))) *
      (((x i.castSucc - x j.succ - delta) * (x i.castSucc - x j.succ + delta - 1)) /
      ((x i.castSucc - x j.succ) * (x i.castSucc - x j.succ - 1))) =
      _ * ((x j.succ - y i) / (x j.succ - y i + 1 - delta)) *
        ((x j.succ - x i.castSucc + (1 - delta)) / (x j.succ - x i.castSucc))
    have h0 : x i.castSucc - x j.succ ≠ 0 := by linarith
    have h1 : x i.castSucc - x j.succ - 1 ≠ 0 := by linarith
    have hd' : x i.castSucc - x j.succ - delta ≠ 0 := by linarith
    have h0' : x j.succ - x i.castSucc ≠ 0 := by linarith
    have hyden : y i - x j.succ + delta - 1 ≠ 0 := by
      have hp : top.val j.succ + 1 ≤ mu.val i := (Nat.succ_le_of_lt hj).trans (mu.property hij)
      have hpR : (top.val j.succ : ℝ) + 1 ≤ mu.val i := by exact_mod_cast hp
      have hidx : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
      have hm := mul_nonneg hd.le (show 0 ≤ (j.val : ℝ) - i.val by linarith)
      dsimp only [x, y]
      rw [show signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
        -(signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) by ring,
        signatureSpectralNode_cross_sub]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith
    have hyden' : x j.succ - y i + 1 - delta ≠ 0 := by
      intro hz
      apply hyden
      linarith only [hz]
    field_simp [h0, h1, hd', h0', hyden, hyden']
    ring
  · simp only [Signature.raiseSet_val, ha, hb, ite_false, Nat.add_zero,
      stripPairHook, and_false, stripPairKernel, false_and, mul_one]

end CBetaE

end
