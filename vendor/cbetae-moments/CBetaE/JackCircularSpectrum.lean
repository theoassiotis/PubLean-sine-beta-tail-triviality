/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PrefixJackPatterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rectangular spectral gap for the circular Jack eigenvalues

These are arithmetic identities for the explicit source signatures. The
differential eigenfunction and circular integration-by-parts identities are
separate obligations; neither is a premise or conclusion of this module.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def jackCircularEigenvalue {n : ℕ} (delta : ℝ) (top : Signature n) : ℝ :=
  (∑ i, (top.val i : ℝ) ^ 2) +
    delta * ∑ i : Fin n, ∑ j : Fin n, if i < j then (top.val i : ℝ) - top.val j else 0

theorem jackCircularEigenvalue_rectangle (delta : ℝ) (n L : ℕ) :
    jackCircularEigenvalue delta (constantSignature n L) = (n : ℝ) * (L : ℝ) ^ 2 := by
  simp only [jackCircularEigenvalue, constantSignature, sub_self, ite_self, sum_const_zero,
    mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem jackCircular_pairSum_nonneg {n : ℕ} (top : Signature n) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, if i < j then (top.val i : ℝ) - top.val j else 0 := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs with hij
  · exact sub_nonneg.mpr (by exact_mod_cast top.property hij.le)
  · exact le_rfl

theorem jackCircularEigenvalue_gap {n : ℕ} (delta : ℝ) (top : Signature n) (L : ℕ)
    (hdegree : rowSum top.val = n * L) :
    jackCircularEigenvalue delta top - (n : ℝ) * (L : ℝ) ^ 2 =
      (∑ i, ((top.val i : ℝ) - L) ^ 2) +
        delta * ∑ i : Fin n, ∑ j : Fin n, if i < j then (top.val i : ℝ) - top.val j else 0 := by
  have hs : (∑ i, (top.val i : ℝ)) = (n : ℝ) * L := by exact_mod_cast hdegree
  have hsq : (∑ i, ((top.val i : ℝ) - L) ^ 2) =
      (∑ i, (top.val i : ℝ) ^ 2) - (n : ℝ) * (L : ℝ) ^ 2 := by
    calc
      _ = ∑ i, ((top.val i : ℝ) ^ 2 - 2 * (L : ℝ) * top.val i + (L : ℝ) ^ 2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [hsq]
  unfold jackCircularEigenvalue
  ring

theorem jackCircularEigenvalue_rectangle_lt {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (L : ℕ) (hdegree : rowSum top.val = n * L)
    (hne : top ≠ constantSignature n L) :
    (n : ℝ) * (L : ℝ) ^ 2 < jackCircularEigenvalue delta top := by
  have hi : ∃ i : Fin n, top.val i ≠ L := by
    by_contra hn
    push Not at hn
    exact hne (Subtype.ext (funext hn))
  obtain ⟨i, hi⟩ := hi
  have hp : 0 < ∑ j : Fin n, ((top.val j : ℝ) - L) ^ 2 := by
    apply sum_pos' (fun j _ => sq_nonneg _)
    exact ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi))⟩
  have hm := mul_nonneg hd.le (jackCircular_pairSum_nonneg top)
  have hg := jackCircularEigenvalue_gap delta top L hdegree
  linarith only [hp, hm, hg]

theorem jackCircularEigenvalue_eq_rectangle_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (L : ℕ) (hdegree : rowSum top.val = n * L) :
    jackCircularEigenvalue delta top = (n : ℝ) * (L : ℝ) ^ 2 ↔ top = constantSignature n L := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (jackCircularEigenvalue_rectangle_lt hd top L hdegree hn)) h
  · rintro rfl
    exact jackCircularEigenvalue_rectangle delta n L

end CBetaE

end
