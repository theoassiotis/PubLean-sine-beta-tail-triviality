/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedJackInterpolation
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Degree filtration for the shifted polynomial construction -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem totalDegree_eval₂_affine_le {σ τ : Type*}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  apply le_trans (MvPolynomial.totalDegree_mul _ _)
  rw [MvPolynomial.totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i := sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

theorem totalDegree_subsetShift_le {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : (subsetShift s p).totalDegree ≤ p.totalDegree := by
  change (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i - if i ∈ s then 1 else 0) p).totalDegree ≤ _
  apply totalDegree_eval₂_affine_le
  intro i
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
    simpa only [MvPolynomial.C_1, MvPolynomial.totalDegree_X] using
      MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (R := ℝ) i) 1
  · simp only [hi, ite_false, sub_zero, MvPolynomial.totalDegree_X, le_refl]

theorem totalDegree_polynomialAlternation_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (polynomialAlternation p).totalDegree ≤ p.totalDegree := by
  unfold polynomialAlternation
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [permutationSignPolynomial, MvPolynomial.totalDegree_C, zero_add] using
      MvPolynomial.totalDegree_rename_le e p)

theorem isHomogeneous_polynomialAlternation {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) : (polynomialAlternation p).IsHomogeneous d := by
  unfold polynomialAlternation
  apply MvPolynomial.IsHomogeneous.sum
  intro e _
  exact hp.rename_isHomogeneous.C_mul _

theorem isHomogeneous_circularVandermonde (n : ℕ) :
    (circularVandermonde n).IsHomogeneous (∑ i : Fin n, (n - 1 - i.val)) := by
  rw [← polynomialAlternation_staircase (n := n) 0]
  simp only [MvPolynomial.C_0, add_zero]
  apply isHomogeneous_polynomialAlternation
  exact MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X_pow i _)

theorem totalDegree_circularVandermonde (n : ℕ) :
    (circularVandermonde n).totalDegree = ∑ i : Fin n, (n - 1 - i.val) :=
  (isHomogeneous_circularVandermonde n).totalDegree (circularVandermonde_ne_zero n)

theorem totalDegree_shiftedElementarySeed_le {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    (shiftedElementarySeed delta r p).totalDegree ≤
      (∑ i : Fin n, (n - 1 - i.val)) + r + p.totalDegree := by
  rw [shiftedElementarySeed_eq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  have hcard : s.card = r := (mem_powersetCard.mp hs).2
  have hk : (∏ i, shiftedRowKernel delta s i i).totalDegree ≤
      (∑ i : Fin n, (n - 1 - i.val)) + r := by
    calc
      _ ≤ ∑ i, (shiftedRowKernel delta s i i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i : Fin n, ((n - 1 - i.val) + if i ∈ s then 1 else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_true, MvPolynomial.totalDegree_X_pow, le_refl]
        · simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_false, add_zero]
          apply le_trans (MvPolynomial.totalDegree_pow _ _)
          have hd : (MvPolynomial.X i + MvPolynomial.C delta : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
            simpa only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, max_eq_left (by omega : 0 ≤ 1)] using
              MvPolynomial.totalDegree_add (MvPolynomial.X i) (MvPolynomial.C delta)
          simpa using Nat.mul_le_mul_left (n - 1 - i.val) hd
      _ = _ := by simp [sum_add_distrib, hcard]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add hk (totalDegree_subsetShift_le s p))

theorem totalDegree_shiftedElementaryOperator_le {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    (shiftedElementaryOperator delta r p).val.totalDegree ≤ p.val.totalDegree + r := by
  by_cases hz : (shiftedElementaryOperator delta r p).val = 0
  · rw [hz, MvPolynomial.totalDegree_zero]
    omega
  have hb := (totalDegree_polynomialAlternation_le (shiftedElementarySeed delta r p.val)).trans
    (totalDegree_shiftedElementarySeed_le delta r p.val)
  rw [shiftedElementaryOperator_spec,
    MvPolynomial.totalDegree_mul_of_isDomain (circularVandermonde_ne_zero n) hz,
    totalDegree_circularVandermonde] at hb
  omega

theorem totalDegree_shiftedJackPolynomial_le {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) : (shiftedJackPolynomial delta hd top).val.totalDegree ≤ rowSum top.val := by
  suffices ∀ m, ∀ lam : Signature n, lam.pieriWeight = m →
      (shiftedJackPolynomial delta hd lam).val.totalDegree ≤ rowSum lam.val from this _ top rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lam hweight
    by_cases hcol : lam.columnSupport.Nonempty
    · have hp := ih lam.columnPredecessor.pieriWeight
        (by rw [← hweight]; exact lam.columnPredecessor_weight_lt hcol) lam.columnPredecessor rfl
      have hsize : rowSum lam.val = rowSum lam.columnPredecessor.val + lam.columnSupport.card := by
        simpa only [Signature.raised_columnStrip] using lam.columnStrip.rowSum_raised
      rw [shiftedJackPolynomial_recursion delta hd lam hcol]
      simp only [Subalgebra.coe_sub]
      apply le_trans (MvPolynomial.totalDegree_sub _ _)
      apply max_le
      · exact (totalDegree_shiftedElementaryOperator_le _ _ _).trans (by omega)
      · change ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).val
          (∑ s : lam.columnPredecessor.StripIndex lam.columnSupport.card,
            if s = lam.columnStrip then 0 else stripHookProduct delta lam.columnPredecessor s.val •
              shiftedJackPolynomial delta hd s.raised)).totalDegree ≤ _
        rw [map_sum]
        apply MvPolynomial.totalDegree_finsetSum_le
        intro s _
        by_cases hs : s = lam.columnStrip
        · simp only [hs, ite_true, map_zero, MvPolynomial.totalDegree_zero, Nat.zero_le]
        · simp only [hs, ite_false]
          have ho := ih s.raised.pieriWeight
            (by rw [← hweight]; exact lam.other_columnStrip_weight_lt s hs) s.raised rfl
          exact (MvPolynomial.totalDegree_smul_le _ _).trans (ho.trans (by rw [s.rowSum_raised]; omega))
    · rw [shiftedJackPolynomial, dite_eq_right hcol]
      simp only [Subalgebra.coe_one, MvPolynomial.totalDegree_one, Nat.zero_le]

end CBetaE

end
