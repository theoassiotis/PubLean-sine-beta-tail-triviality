/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternCoordinateLimits
public import CBetaE.StrictRows
public import CBetaE.BranchingDensityLimit

/-! # Interior sequential convergence of the full paired-pattern weight -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE.Continuous

theorem sum_paired_edge_lengths (m : ℕ) :
    (∑ r : Fin m, (r.val : ℝ)) + (∑ r : Fin m, ((r.val + 1 : ℕ) : ℝ)) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one] at *
    nlinarith

theorem denominator_pattern_degree (delta : ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N) :
    (∏ r : Fin m, (N : ℝ) ^ ((r.val : ℝ) * (delta - 1))) *
      (∏ r : Fin m, (N : ℝ) ^ (((r.val + 1 : ℕ) : ℝ) * (delta - 1))) =
        (N : ℝ) ^ ((m : ℝ) ^ 2 * (delta - 1)) := by
  have hNp : (0 : ℝ) < N := by positivity
  rw [← Real.rpow_sum_of_pos hNp, ← Real.rpow_sum_of_pos hNp,
    ← Real.rpow_add hNp, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
    sum_paired_edge_lengths]

/-- Any sequence of exact constrained arrays approaching a strict continuous
array has the prescribed full-weight limit, for every positive delta. -/
theorem tendsto_pattern_weight_interior {k q : ℕ} (hq : 0 < q) {delta : ℝ} (hd : 0 < delta)
    (a : ∀ N : ℕ, IPattern N k q) {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q)
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ => (a N).val.weight delta /
      (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1))) atTop
      (𝓝 (arrayDensity k q delta hd x).toReal) := by
  have hl (r : Fin (k * q)) := tendsto_branchingDensity hd
    (fun N => (a N).val.left.row r.val (Nat.le_of_lt r.isLt))
    (fun N => (a N).val.left.row (r.val + 1) r.isLt)
    (fun N => (a N).val.left.antitone_row _ _) (fun N => (a N).val.left.interlaces _ _)
    (leftRow (restore x) r.val (Nat.le_of_lt r.isLt)) (leftRow (restore x) (r.val + 1) r.isLt)
    (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)
    (fun i => tendsto_pattern_leftRow hq a ha _ _ i)
    (fun i => tendsto_pattern_leftRow hq a ha _ _ i)
  have hr (r : Fin (k * q)) := tendsto_branchingDensity hd
    (fun N => (a N).val.right.row (r.val + 1) r.isLt)
    (fun N => CBetaE.edgeExtension N ((a N).val.right.row r.val (Nat.le_of_lt r.isLt)))
    (fun N => (a N).val.right.antitone_row _ _)
    (fun N => CBetaE.interlaces_edgeExtension ((a N).val.right.interlaces _ _)
      ((a N).val.right_le _ _))
    (rightRow (restore x) (r.val + 1) r.isLt)
    (edgeExtension (rightRow (restore x) r.val (Nat.le_of_lt r.isLt)))
    (rightRow_strictAnti hx _ _) (rightRow_strictly_interlaces_extension hx r.val r.isLt)
    (fun i => tendsto_pattern_rightRow hq a ha _ _ i)
    (tendsto_scaled_edgeExtension (fun N => (a N).val.right.row r.val (Nat.le_of_lt r.isLt))
      (rightRow (restore x) r.val (Nat.le_of_lt r.isLt))
      (fun i => tendsto_pattern_rightRow hq a ha _ _ i))
  have h := (tendsto_finsetProd Finset.univ (fun r _ => hl r)).mul
    (tendsto_finsetProd Finset.univ (fun r _ => hr r))
  have h' : Tendsto (fun N : ℕ =>
      (∏ r : Fin (k * q), branchingProduct delta
        ((a N).val.left.row r.val (by omega)) ((a N).val.left.row (r.val + 1) r.isLt) /
        (N : ℝ) ^ ((r.val : ℝ) * (delta - 1))) *
      (∏ r : Fin (k * q), branchingProduct delta ((a N).val.right.row (r.val + 1) r.isLt)
        (CBetaE.edgeExtension N ((a N).val.right.row r.val (by omega))) /
        (N : ℝ) ^ (((r.val + 1 : ℕ) : ℝ) * (delta - 1))))
      atTop (𝓝 (arrayDensity k q delta hd x).toReal) := by
    simpa only [arrayDensity, ENNReal.toReal_mul, ENNReal.toReal_prod] using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  change (∏ r : Fin (k * q), branchingProduct delta
      ((a N).val.left.row r.val (by omega)) ((a N).val.left.row (r.val + 1) r.isLt) /
      (N : ℝ) ^ ((r.val : ℝ) * (delta - 1))) *
    (∏ r : Fin (k * q), branchingProduct delta ((a N).val.right.row (r.val + 1) r.isLt)
      (CBetaE.edgeExtension N ((a N).val.right.row r.val (by omega))) /
      (N : ℝ) ^ (((r.val + 1 : ℕ) : ℝ) * (delta - 1))) = _
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm,
    denominator_pattern_degree delta (k * q) (by omega)]
  rfl

end CBetaE.Continuous

end
