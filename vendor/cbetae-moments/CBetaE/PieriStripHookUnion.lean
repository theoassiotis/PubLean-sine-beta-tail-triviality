/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripInsertion

/-! # Hook coefficients for two disjoint simultaneous strips -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem hookGapFactor_reflection (delta gap : ℝ) :
    hookGapFactor delta (1 - gap) = hookGapFactor delta gap := by
  unfold hookGapFactor
  congr 1 <;> ring

noncomputable def stripUnionCorrection {n : ℕ} (delta : ℝ) (top : Signature n)
    (s t : Finset (Fin n)) : ℝ :=
  ∏ i ∈ t, ∏ j ∈ s, hookGapFactor delta
    (signatureSpectralNode delta top i - signatureSpectralNode delta top j)

theorem stripHookProduct_disjoint_union {n : ℕ} (delta : ℝ) (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t) :
    stripHookProduct delta top s * stripHookProduct delta (top.raiseSet s hs) t =
      stripHookProduct delta top (s ∪ t) * stripUnionCorrection delta top s t := by
  let x := signatureSpectralNode delta top
  let c : Fin n → Fin n → ℝ := fun i j =>
    if i ∈ t ∧ j ∈ s then hookGapFactor delta (x i - x j) else 1
  have hnot (i : Fin n) (hi : i ∈ s) : i ∉ t := fun hit => (Finset.disjoint_left.mp hst) hi hit
  have hf (i j : Fin n) :
      stripHookPair delta top s i j * stripHookPair delta (top.raiseSet s hs) t i j =
      stripHookPair delta top (s ∪ t) i j * (if i < j then c i j * c j i else 1) := by
    by_cases hij : i < j
    · by_cases his : i ∈ s
      · have hit := hnot i his
        by_cases hjs : j ∈ s
        · have hjt := hnot j hjs
          simp [stripHookPair, hij, his, hit, hjs, hjt, c]
        · by_cases hjt : j ∈ t
          · simp only [stripHookPair, hij, his, hit, hjs, hjt, not_true_eq_false,
              not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false,
              one_mul, signatureSpectralNode_raiseSet, add_zero, Finset.mem_union,
              true_or, false_or, c]
            change hookGapFactor delta (x i + 1 - x j) = hookGapFactor delta (x j - x i)
            rw [show x i + 1 - x j = 1 - (x j - x i) by ring, hookGapFactor_reflection]
          · simp [stripHookPair, hij, his, hit, hjs, hjt, c]
      · by_cases hit : i ∈ t
        · by_cases hjs : j ∈ s
          · have hjt := hnot j hjs
            simp [stripHookPair, hij, his, hit, hjs, hjt, c, x]
          · by_cases hjt : j ∈ t
            · simp [stripHookPair, hij, his, hit, hjs, hjt, c]
            · simp [stripHookPair, hij, his, hit, hjs, hjt, c]
        · by_cases hjs : j ∈ s
          · have hjt := hnot j hjs
            simp [stripHookPair, hij, his, hit, hjs, hjt, c]
          · by_cases hjt : j ∈ t
            · simp [stripHookPair, hij, his, hit, hjs, hjt, c, signatureSpectralNode_raiseSet]
            · simp [stripHookPair, hij, his, hit, hjs, hjt, c]
    · simp [stripHookPair, hij]
  have hdiag (i : Fin n) : c i i = 1 := by
    by_cases his : i ∈ s
    · simp [c, his, hnot i his]
    · simp [c, his]
  have hc : (∏ i : Fin n, ∏ j : Fin n, if i < j then c i j * c j i else 1) =
      stripUnionCorrection delta top s t := by
    rw [prod_strict_pair_symm c hdiag]
    have hrow (i : Fin n) : (∏ j : Fin n, c i j) =
        if i ∈ t then ∏ j ∈ s, hookGapFactor delta (x i - x j) else 1 := by
      by_cases hi : i ∈ t
      · simp only [c, hi, true_and, ite_true, Finset.prod_ite_mem, Finset.univ_inter]
      · simp only [c, hi, false_and, ite_false, Finset.prod_const_one]
    simp_rw [hrow]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  simp only [stripHookProduct_eq_prod_pair]
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i : Fin n, ∏ j : Fin n, stripHookPair delta top s i j *
        stripHookPair delta (top.raiseSet s hs) t i j := by simp only [Finset.prod_mul_distrib]
    _ = _ := by simp_rw [hf, Finset.prod_mul_distrib]; rw [hc]

theorem hookGapFactor_pos_of_pos_gap {delta q : ℝ} (hd : 0 < delta) (hq : 1 + delta ≤ q) :
    0 < hookGapFactor delta q :=
  div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem hookGapFactor_pos_of_neg_gap {delta q : ℝ} (hd : 0 < delta) (hq : q ≤ -delta) :
    0 < hookGapFactor delta q := by
  apply div_pos
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem stripUnionCorrection_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t) :
    0 < stripUnionCorrection delta top s t := by
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  have his : i ∉ s := fun h => (Finset.disjoint_left.mp hst) h hi
  have hne : i ≠ j := by intro h; subst j; exact his hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hookGapFactor_pos_of_pos_gap hd (signatureSpectralNode_strip_gap hd top s hs hij his hj)
  · have hg := signatureSpectralNode_gap hd top hji
    apply hookGapFactor_pos_of_neg_gap hd
    linarith only [hg]

theorem stripUnionCorrection_swap_raiseSet {n : ℕ} (delta : ℝ) (top : Signature n)
    (s t : Finset (Fin n)) (hs : top.CanRaiseSet s) (hst : Disjoint s t) :
    stripUnionCorrection delta top s t = stripUnionCorrection delta (top.raiseSet s hs) t s := by
  unfold stripUnionCorrection
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  have hjs : j ∉ s := fun h => (Finset.disjoint_left.mp hst) h hj
  simp only [signatureSpectralNode_raiseSet, hi, hjs, ite_true, ite_false, add_zero]
  rw [show signatureSpectralNode delta top i + 1 - signatureSpectralNode delta top j =
    1 - (signatureSpectralNode delta top j - signatureSpectralNode delta top i) by ring,
    hookGapFactor_reflection]

end CBetaE

end
