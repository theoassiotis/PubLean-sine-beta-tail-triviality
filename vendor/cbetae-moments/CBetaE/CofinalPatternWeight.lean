/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternWeightLimit
public import CBetaE.CofinalPatternCoordinates
public import CBetaE.CofinalDensityLimits

/-! # Full-weight convergence along arbitrary cofinal denominators -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE.Continuous

theorem tendsto_pattern_weight_interior_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {k q : ℕ} (hq : 0 < q) {delta : ℝ} (hd : 0 < delta)
    (a : ∀ N : α, IPattern (den N) k q) {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q)
    (ha : Tendsto (fun N => restrict (normalisedSquare (a N).val)) l (𝓝 x)) :
    Tendsto (fun N : α => (a N).val.weight delta /
      (den N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1))) l
      (𝓝 (arrayDensity k q delta hd x).toReal) := by
  have hl (r : Fin (k * q)) := tendsto_branchingDensity_along den hD hd
    (fun N => (a N).val.left.row r.val (Nat.le_of_lt r.isLt))
    (fun N => (a N).val.left.row (r.val + 1) r.isLt)
    (fun N => (a N).val.left.antitone_row _ _) (fun N => (a N).val.left.interlaces _ _)
    (leftRow (restore x) r.val (Nat.le_of_lt r.isLt)) (leftRow (restore x) (r.val + 1) r.isLt)
    (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)
    (fun i => tendsto_pattern_leftRow_along den hD hq a ha _ _ i)
    (fun i => tendsto_pattern_leftRow_along den hD hq a ha _ _ i)
  have hr (r : Fin (k * q)) := tendsto_branchingDensity_along den hD hd
    (fun N => (a N).val.right.row (r.val + 1) r.isLt)
    (fun N => CBetaE.edgeExtension (den N) ((a N).val.right.row r.val (Nat.le_of_lt r.isLt)))
    (fun N => (a N).val.right.antitone_row _ _)
    (fun N => CBetaE.interlaces_edgeExtension ((a N).val.right.interlaces _ _)
      ((a N).val.right_le _ _))
    (rightRow (restore x) (r.val + 1) r.isLt)
    (edgeExtension (rightRow (restore x) r.val (Nat.le_of_lt r.isLt)))
    (rightRow_strictAnti hx _ _) (rightRow_strictly_interlaces_extension hx r.val r.isLt)
    (fun i => tendsto_pattern_rightRow_along den hD hq a ha _ _ i)
    (tendsto_scaled_edgeExtension_along den hD (fun N => (a N).val.right.row r.val (Nat.le_of_lt r.isLt))
      (rightRow (restore x) r.val (Nat.le_of_lt r.isLt))
      (fun i => tendsto_pattern_rightRow_along den hD hq a ha _ _ i))
  have h := (tendsto_finsetProd Finset.univ (fun r _ => hl r)).mul
    (tendsto_finsetProd Finset.univ (fun r _ => hr r))
  have h' : Tendsto (fun N : α =>
      (∏ r : Fin (k * q), branchingProduct delta
        ((a N).val.left.row r.val (by omega)) ((a N).val.left.row (r.val + 1) r.isLt) /
        (den N : ℝ) ^ ((r.val : ℝ) * (delta - 1))) *
      (∏ r : Fin (k * q), branchingProduct delta ((a N).val.right.row (r.val + 1) r.isLt)
        (CBetaE.edgeExtension (den N) ((a N).val.right.row r.val (by omega))) /
        (den N : ℝ) ^ (((r.val + 1 : ℕ) : ℝ) * (delta - 1))))
      l (𝓝 (arrayDensity k q delta hd x).toReal) := by
    simpa only [arrayDensity, ENNReal.toReal_mul, ENNReal.toReal_prod] using h
  apply h'.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1)] with N hN
  change (∏ r : Fin (k * q), branchingProduct delta
      ((a N).val.left.row r.val (by omega)) ((a N).val.left.row (r.val + 1) r.isLt) /
      (den N : ℝ) ^ ((r.val : ℝ) * (delta - 1))) *
    (∏ r : Fin (k * q), branchingProduct delta ((a N).val.right.row (r.val + 1) r.isLt)
      (CBetaE.edgeExtension (den N) ((a N).val.right.row r.val (by omega))) /
      (den N : ℝ) ^ (((r.val + 1 : ℕ) : ℝ) * (delta - 1))) = _
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm,
    denominator_pattern_degree delta (k * q) (by omega)]
  rfl


end CBetaE.Continuous

end
