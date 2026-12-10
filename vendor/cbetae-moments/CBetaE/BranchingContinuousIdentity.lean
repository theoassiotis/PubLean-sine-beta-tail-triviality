/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingProductLimits
public import CBetaE.Frozen.ContinuousBranchingDensity
public import CBetaE.TriangularProducts

/-! # The triangular continuous weight in symmetric gap coordinates -/

@[expose] public section

namespace CBetaE

theorem interlacing_cross_product {n : ℕ} (p : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hy : Antitone y) (hi : Continuous.Interlaces y z) :
    (∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ p) =
      ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
        (y i - z j.succ) ^ p * (z i.castSucc - y j) ^ p else 1 := by
  rw [rectangular_prod_eq_triangular]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · have h1 : 0 ≤ z i.castSucc - y j := sub_nonneg.mpr ((hy hij).trans (hi i).2)
    have h2 : z j.succ - y i ≤ 0 := sub_nonpos.mpr ((hi j).1.trans (hy hij))
    simp only [ite_eq_left hij, abs_of_nonneg h1, abs_of_nonpos h2, neg_sub]
    exact mul_comm _ _
  · simp only [ite_eq_right hij]

/-- The first displayed continuous branching formula equals the symmetric
cross-gap product divided by the two within-row products, over the reals. -/
theorem branchingLimitProduct_eq_symmetric_ratio {n : ℕ} (delta : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hy : Antitone y) (hi : Continuous.Interlaces y z) :
    branchingLimitProduct delta y z =
      (∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ (delta - 1)) /
      (Real.Gamma delta ^ n *
        ((∏ i : Fin n, ∏ j : Fin n, if i < j then (y i - y j) ^ (delta - 1) else 1) *
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          if i < j then (z i - z j) ^ (delta - 1) else 1))) := by
  unfold branchingLimitProduct branchingLimitFactor
  rw [triangular_ratio_product, ← interlacing_cross_product (delta - 1) hy hi,
    ← upper_pair_prod_eq_triangular (fun i j => (z i - z j) ^ (delta - 1))]

theorem strictly_interlacing_upper_strictAnti {n : ℕ}
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) : StrictAnti z :=
  Fin.strictAnti_iff_succ_lt.mpr fun i => (hi i).1.trans (hi i).2

/-- No cross-row gap vanishes at a strictly interlacing pair. -/
theorem strictly_interlacing_cross_gap_pos {n : ℕ}
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (i : Fin (n + 1)) (j : Fin n) : 0 < |z i - y j| := by
  have hz := strictly_interlacing_upper_strictAnti hi
  by_cases hij : i ≤ j.castSucc
  · exact abs_pos.mpr (sub_ne_zero.mpr
      ((hi j).2.trans_le (hz.antitone hij)).ne')
  · have hji : j.succ ≤ i := by
      have := i.isLt; have := j.isLt
      change ¬ i.val ≤ j.val at hij
      change j.val + 1 ≤ i.val
      omega
    exact abs_pos.mpr (sub_ne_zero.mpr ((hz.antitone hji).trans_lt (hi j).1).ne)

end CBetaE

end
