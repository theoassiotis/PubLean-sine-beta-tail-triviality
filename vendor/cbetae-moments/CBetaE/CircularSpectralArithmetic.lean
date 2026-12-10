/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularSourceSpectralExpression

/-! # Identifying the extracted scalar with the circular Jack eigenvalue -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_circularPairs_sub_rho (n : ℕ) (f : Fin n → ℝ) :
    (∑ ij ∈ circularPairs n, (f ij.1 - f ij.2)) =
      2 * (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * f i) -
        ((n - 1 : ℕ) : ℝ) * ∑ i, f i := by
  have hu : (∑ ij ∈ circularPairs n, f ij.1) =
      ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * f i := by
    rw [sum_circularPairs]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    have hs : (univ.filter fun j : Fin n => i < j) = Ioi i := by ext j; simp
    rw [hs]
    change (∑ _j ∈ Ioi i, f i) = _
    rw [sum_const, nsmul_eq_mul, Fin.card_Ioi]
  have hl : (∑ ij ∈ circularPairs n, f ij.2) = ∑ i : Fin n, (i.val : ℝ) * f i := by
    rw [sum_circularPairs, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    have hs : (univ.filter fun j : Fin n => j < i) = Iio i := by ext j; simp
    rw [hs]
    change (∑ _j ∈ Iio i, f i) = _
    rw [sum_const, nsmul_eq_mul, Fin.card_Iio]
  rw [sum_sub_distrib, hu, hl, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hnat : (n - 1 - i.val) + i.val = n - 1 := by omega
  have hreal : ((n - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have he : (i.val : ℝ) = ((n - 1 : ℕ) : ℝ) - ((n - 1 - i.val : ℕ) : ℝ) := by linarith
  rw [he]
  ring

theorem circularSpectralExpression_eq_jackCircularEigenvalue {n : ℕ} (delta : ℝ) (top : Signature n) :
    circularSpectralExpression delta top = jackCircularEigenvalue delta top := by
  let r : Fin n → ℝ := fun i => (n - 1 - i.val : ℕ)
  let l : Fin n → ℝ := fun i => top.val i
  let x := signatureSpectralNode delta top
  let d : ℝ := rowSum top.val
  have hdegree : (∑ i, l i) = d := by simp only [l, d, rowSum, Nat.cast_sum]
  have hsum : (∑ i, x i) = d + delta * staircaseSum n := by
    change (∑ i, (l i + delta * r i)) = _
    rw [sum_add_distrib, ← mul_sum, hdegree]
    rfl
  have hxsq := square_sum_eq_diagonal_add_pairs n x
  rw [hsum] at hxsq
  have hrsq := square_sum_eq_diagonal_add_pairs n r
  change staircaseSum n ^ 2 = (∑ i, r i ^ 2) + 2 * staircasePairSum n at hrsq
  have hxterm (i : Fin n) : x i ^ 2 = l i ^ 2 + 2 * delta * (r i * l i) + delta ^ 2 * r i ^ 2 := by
    dsimp only [x, signatureSpectralNode, l, r]
    ring
  have hnode : (∑ i, x i ^ 2) = (∑ i, l i ^ 2) +
      2 * delta * (∑ i, r i * l i) + delta ^ 2 * (∑ i, r i ^ 2) := by
    simp_rw [hxterm]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hgap : (∑ i : Fin n, ∑ j : Fin n, if i < j then (top.val i : ℝ) - top.val j else 0) =
      2 * (∑ i, r i * l i) - ((n - 1 : ℕ) : ℝ) * d := by
    change (∑ i : Fin n, ∑ j : Fin n, if i < j then l i - l j else 0) = _
    rw [← sum_circularPairs n (fun ij => l ij.1 - l ij.2), sum_circularPairs_sub_rho, hdegree]
  rw [jackCircularEigenvalue, hgap, circularSpectralExpression]
  change d ^ 2 + 2 * delta * staircaseSum n * d + 2 * delta ^ 2 * staircasePairSum n -
      2 * (∑ ij ∈ circularPairs n, x ij.1 * x ij.2) - delta * ((n - 1 : ℕ) : ℝ) * d =
    (∑ i, l i ^ 2) + delta * (2 * (∑ i, r i * l i) - ((n - 1 : ℕ) : ℝ) * d)
  linear_combination hxsq - delta ^ 2 * hrsq + hnode

end CBetaE

end
