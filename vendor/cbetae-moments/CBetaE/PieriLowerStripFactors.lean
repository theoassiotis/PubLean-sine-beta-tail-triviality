/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerDoubleShift
public import CBetaE.PieriTopStripBoundary
public import CBetaE.PieriInterlacingNodeBounds

/-! # Pairwise lower-strip hook matching for the actual source factors -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem signatureSpectralNode_raiseSet {n : ℕ} (delta : ℝ) (mu : Signature n)
    (s : Finset (Fin n)) (hs : mu.CanRaiseSet s) (j : Fin n) :
    signatureSpectralNode delta (mu.raiseSet s hs) j =
      signatureSpectralNode delta mu j + if j ∈ s then 1 else 0 := by
  by_cases hj : j ∈ s <;>
    simp only [signatureSpectralNode, Signature.raiseSet_val, hj, ite_true, ite_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

noncomputable def lowerStripCrossFactor {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) (a : Fin (n + 1)) : ℝ :=
  (signatureSpectralNode delta top a - signatureSpectralNode delta mu k - 1) /
    (signatureSpectralNode delta top a - signatureSpectralNode delta mu k - delta)

theorem branchFactor_lower_strip_hook {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (s : Finset (Fin n))
    (hs : mu.CanRaiseSet s) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces (mu.raiseSet s hs).val top.val) (i j : Fin n) (hij : i ≤ j) :
    branchFactor delta (top.val i.castSucc) ((mu.raiseSet s hs).val i)
        ((mu.raiseSet s hs).val j) (top.val j.succ) (j.val - i.val) *
      stripPairKernel (delta - 1) (signatureSpectralNode delta (mu.raiseSet s hs)) s i j *
      ((if i ∈ s then lowerStripCrossFactor delta mu top i j.succ else 1) *
        (if j ∈ s then lowerStripCrossFactor delta mu top j i.castSucc else 1)) =
    branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ) (j.val - i.val) *
      stripPairHook delta (signatureSpectralNode delta mu) s i j := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  have htop (hj : j ∈ s) : mu.val j < top.val i.castSucc := by
    have h := (hi' j).2
    have ht := top.property (Fin.castSucc_le_castSucc_iff.mpr hij)
    simp only [Signature.raiseSet_val, hj, ite_true] at h
    omega
  have hxgap (hj : j ∈ s) : 1 + delta ≤ x i.castSucc - y j :=
    interlacing_node_upper_gap_strict hd mu top i j hij (htop hj)
  have hbottom : 0 ≤ y i - x j.succ := interlacing_node_lower_gap hd mu top hi i j hij
  by_cases ha : i ∈ s <;> by_cases hb : j ∈ s
  · have hu := hxgap hb
    have hn1 : y i - x j.succ + 1 ≠ 0 := by linarith
    have hn2 : x j.succ - y i - delta ≠ 0 := by linarith
    have hn3 : x i.castSucc - y j - 1 ≠ 0 := by linarith
    have hn4 : x i.castSucc - y j - delta ≠ 0 := by linarith
    simp only [Signature.raiseSet_val, ha, hb, ite_true, stripPairKernel, stripPairHook,
      not_true_eq_false, and_false, false_and, ite_false, mul_one, lowerStripCrossFactor]
    rw [branchFactor_raise_bc_spectral hd mu top hi i j hij (htop hb)]
    change _ * ((y i - x j.succ + delta) / (y i - x j.succ + 1)) *
      ((x i.castSucc - y j - delta) / (x i.castSucc - y j - 1)) *
      (((x j.succ - y i - 1) / (x j.succ - y i - delta)) *
        ((x i.castSucc - y j - 1) / (x i.castSucc - y j - delta))) = _
    field_simp [hn1, hn2, hn3, hn4]
    ring
  · have hijlt : i < j := lt_of_le_of_ne hij (fun he => hb (he ▸ ha))
    have hg := signatureSpectralNode_gap hd mu hijlt
    change delta ≤ y i - y j at hg
    have hn1 : y i - x j.succ + 1 ≠ 0 := by linarith
    have hn2 : x j.succ - y i - delta ≠ 0 := by linarith
    have hn3 : y i - y j + delta ≠ 0 := by linarith
    have hn4 : y i + 1 - y j ≠ 0 := by linarith
    simp only [Signature.raiseSet_val, ha, hb, ite_true, ite_false,
      stripPairKernel, stripPairHook, not_false_eq_true, not_true_eq_false,
      and_self, mul_one, signatureSpectralNode_raiseSet,
      add_zero, lowerStripCrossFactor]
    rw [branchFactor_raise_b_spectral hd mu top hi i j hij]
    change _ * (((y i - x j.succ + delta) * (y i - y j + 1)) /
        ((y i - y j + delta) * (y i - x j.succ + 1))) *
      ((y i + 1 - y j + (delta - 1)) / (y i + 1 - y j)) *
      ((x j.succ - y i - 1) / (x j.succ - y i - delta)) = _
    field_simp [hn1, hn2, hn3, hn4]
    ring
  · have hijlt : i < j := lt_of_le_of_ne hij (fun he => ha (he.symm ▸ hb))
    have hp : mu.val j < mu.val i := by
      have h := hs hij
      simp only [ha, hb, ite_false, ite_true, Nat.add_zero] at h
      omega
    have hg := signatureSpectralNode_strip_gap hd mu s hs hijlt ha hb
    change 1 + delta ≤ y i - y j at hg
    have hu := hxgap hb
    have hn0 : y i - y j ≠ 0 := by linarith
    have hn1 : y i - y j - 1 ≠ 0 := by linarith
    have hn2 : y j + 1 - y i ≠ 0 := by linarith
    have hn3 : x i.castSucc - y j - 1 ≠ 0 := by linarith
    have hn4 : x i.castSucc - y j - delta ≠ 0 := by linarith
    simp only [Signature.raiseSet_val, ha, hb, ite_false, ite_true,
      stripPairKernel, stripPairHook, not_false_eq_true, and_self, false_and,
      one_mul, signatureSpectralNode_raiseSet, add_zero, lowerStripCrossFactor]
    rw [branchFactor_raise_c_spectral hd mu top hi i j hijlt hp (htop hb)]
    change _ * (((y i - y j + delta - 1) * (x i.castSucc - y j - delta)) /
        ((y i - y j) * (x i.castSucc - y j - 1))) *
      ((y j + 1 - y i + (delta - 1)) / (y j + 1 - y i)) *
      ((x i.castSucc - y j - 1) / (x i.castSucc - y j - delta)) =
      _ * (((y i - y j - delta) * (y i - y j + delta - 1)) /
        ((y i - y j) * (y i - y j - 1)))
    field_simp [hn0, hn1, hn2, hn3, hn4]
    ring
  · simp only [Signature.raiseSet_val, ha, hb, ite_false, Nat.add_zero,
      stripPairKernel, stripPairHook, false_and, and_false, mul_one]

end CBetaE

end
