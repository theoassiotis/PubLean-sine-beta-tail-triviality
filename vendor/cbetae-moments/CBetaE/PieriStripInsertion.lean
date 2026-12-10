/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripWallKernel
public import Mathlib.Data.Finset.Max

/-! # Increasing the first selected part of a vertical strip -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace Signature

theorem canRaise_of_min_insert {n : ℕ} (top : Signature n) (k : Fin n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet (insert k s)) (hmin : ∀ j ∈ s, k < j) : top.CanRaise k := by
  intro j hj
  have hjs : j ∉ s := fun h => lt_asymm hj (hmin j h)
  have h := hs hj.le
  simp only [Finset.mem_insert, hjs, ne_of_lt hj, or_false,
    true_or, ite_true, ite_false, Nat.add_zero] at h
  omega

theorem raise_add_insert_indicator {n : ℕ} (top : Signature n) (k : Fin n) (hk : top.CanRaise k)
    (s : Finset (Fin n)) (hks : k ∉ s) (j : Fin n) :
    (top.raise k hk).val j + (if j ∈ s then 1 else 0) =
      top.val j + if j ∈ insert k s then 1 else 0 := by
  by_cases hj : j = k
  · subst j
    simp only [Signature.raise_val, hks, ite_true, ite_false, Nat.add_zero, Finset.mem_insert_self]
  · simp only [Signature.raise_val, ite_false, Nat.add_zero, Finset.mem_insert, hj, false_or]

theorem canRaiseSet_after_min_insert {n : ℕ} (top : Signature n) (k : Fin n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet (insert k s)) (hk : top.CanRaise k) (hks : k ∉ s) :
    (top.raise k hk).CanRaiseSet s := by
  intro a b hab
  simp only [raise_add_insert_indicator top k hk s hks]
  exact hs hab

theorem raiseSet_after_min_insert {n : ℕ} (top : Signature n) (k : Fin n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet (insert k s)) (hk : top.CanRaise k) (hks : k ∉ s) :
    (top.raise k hk).raiseSet s (top.canRaiseSet_after_min_insert k s hs hk hks) =
      top.raiseSet (insert k s) hs := by
  apply Subtype.ext
  funext j
  exact top.raise_add_insert_indicator k hk s hks j

end Signature

noncomputable def hookGapFactor (delta gap : ℝ) : ℝ :=
  ((gap - delta) * (gap + delta - 1)) / (gap * (gap - 1))

noncomputable def stripHookPair {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i < j ∧ i ∉ s ∧ j ∈ s then
    hookGapFactor delta (signatureSpectralNode delta top i - signatureSpectralNode delta top j) else 1

theorem stripHookProduct_eq_prod_pair {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) : stripHookProduct delta top s = ∏ i, ∏ j, stripHookPair delta top s i j := rfl

noncomputable def stripInsertionCorrection {n : ℕ} (delta : ℝ) (top : Signature n)
    (k : Fin n) (s : Finset (Fin n)) : ℝ :=
  ∏ j ∈ s, hookGapFactor delta
    (signatureSpectralNode delta top k + 1 - signatureSpectralNode delta top j)

theorem stripHookProduct_min_insert {n : ℕ} (delta : ℝ) (top : Signature n)
    (k : Fin n) (s : Finset (Fin n)) (hk : top.CanRaise k) (hmin : ∀ j ∈ s, k < j) :
    oneBoxHookProduct delta top k * stripHookProduct delta (top.raise k hk) s =
      stripHookProduct delta top (insert k s) * stripInsertionCorrection delta top k s := by
  have hks : k ∉ s := fun h => lt_irrefl _ (hmin k h)
  let c : Fin n → ℝ := fun j => hookGapFactor delta
    (signatureSpectralNode delta top k + 1 - signatureSpectralNode delta top j)
  have hf (i j : Fin n) :
      stripHookPair delta top {k} i j * stripHookPair delta (top.raise k hk) s i j =
      stripHookPair delta top (insert k s) i j * (if i = k ∧ j ∈ s then c j else 1) := by
    by_cases hik : i = k
    · subst i
      by_cases hjs : j ∈ s
      · have hkj := hmin j hjs
        have hjk := ne_of_gt hkj
        simp only [stripHookPair, Finset.mem_singleton, hkj, hjs, hks, hjk,
          Finset.mem_insert, true_or, false_or,
          not_true_eq_false, not_false_eq_true, and_self, and_false,
          false_and, ite_true, ite_false, one_mul, signatureSpectralNode_raise,
          add_zero, c]
      · by_cases hjk : j = k
        · subst j
          simp [stripHookPair, hks]
        · simp [stripHookPair, hjs, hjk, hks]
    · by_cases hjk : j = k
      · subst j
        by_cases hij : i < k
        · have his : i ∉ s := fun h => lt_asymm hij (hmin i h)
          simp [stripHookPair, hij, hik, his, hks]
        · simp [stripHookPair, hij, hik, hks]
      · simp only [stripHookPair, Finset.mem_singleton, hik, hjk, ite_false,
          signatureSpectralNode_raise, add_zero, Finset.mem_insert, false_or,
          and_false, false_and, not_false_eq_true, mul_one, one_mul]
  have hc : (∏ i : Fin n, ∏ j : Fin n, if i = k ∧ j ∈ s then c j else 1) =
      stripInsertionCorrection delta top k s := by
    have hrow (i : Fin n) : (∏ j : Fin n, if i = k ∧ j ∈ s then c j else 1) =
        if i = k then ∏ j ∈ s, c j else 1 := by
      by_cases hi : i = k
      · simp only [hi, true_and, ite_true, Finset.prod_ite_mem, Finset.univ_inter]
      · simp only [hi, false_and, ite_false, Finset.prod_const_one]
    simp_rw [hrow]
    exact Fintype.prod_ite_eq' k _
  rw [← stripHookProduct_singleton delta top k]
  simp only [stripHookProduct_eq_prod_pair]
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i : Fin n, ∏ j : Fin n, stripHookPair delta top {k} i j *
        stripHookPair delta (top.raise k hk) s i j := by simp only [Finset.prod_mul_distrib]
    _ = _ := by simp_rw [hf, Finset.prod_mul_distrib]; rw [hc]

theorem stripInsertionCorrection_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n)
    (k : Fin n) (s : Finset (Fin n)) (hs : top.CanRaiseSet (insert k s))
    (hk : top.CanRaise k) (hmin : ∀ j ∈ s, k < j) :
    0 < stripInsertionCorrection delta top k s := by
  have hks : k ∉ s := fun h => lt_irrefl _ (hmin k h)
  have he := stripHookProduct_min_insert delta top k s hk hmin
  have hp := mul_pos (oneBoxHookProduct_pos hd top k hk)
    (stripHookProduct_pos hd (top.raise k hk) s (top.canRaiseSet_after_min_insert k s hs hk hks))
  rw [he] at hp
  exact (mul_pos_iff_of_pos_left (stripHookProduct_pos hd top (insert k s) hs)).mp hp

end CBetaE

end
