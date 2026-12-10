/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingParameterComparison
public import CBetaE.EndpointBranchingDensity

/-! # Affine scaling of the positive continuous branching base -/

@[expose] public section

open Finset

namespace CBetaE

theorem branchingLimitFactor_two_affine {n : ℕ} {s : ℝ} (hs : 0 < s) (a : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) (i j : Fin n) :
    branchingLimitFactor 2 (fun i => a + s * y i) (fun i => a + s * z i) i j =
      (if i = j then s else 1) * branchingLimitFactor 2 y z i j := by
  have hgap (x y : ℝ) : a + s * x - (a + s * y) = s * (x - y) := by ring
  by_cases hij : i ≤ j
  · have hden : z i.castSucc - z j.succ ≠ 0 :=
      (sub_pos.mpr (((hi j).1.trans_le (hy.antitone hij)).trans (hi i).2)).ne'
    by_cases he : i = j
    · subst j
      norm_num only [branchingLimitFactor, ite_eq_left le_rfl, ite_eq_left rfl,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two, div_one]
      simp only [hgap, ite_true]
      field_simp [hs.ne', hden]
    · have hdy : y i - y j ≠ 0 := (sub_pos.mpr (hy (lt_of_le_of_ne hij he))).ne'
      norm_num only [branchingLimitFactor, ite_eq_left hij, ite_eq_right he,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul]
      simp only [hgap]
      field_simp [hs.ne', hden, hdy]
  · have he : i ≠ j := fun he => hij he.le
    simp only [branchingLimitFactor, ite_eq_right hij, ite_eq_right he, one_mul]

/-- Only the n diagonal factors scale; every off-diagonal ratio is invariant. -/
theorem branchingLimitProduct_two_affine {n : ℕ} {s : ℝ} (hs : 0 < s) (a : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    branchingLimitProduct 2 (fun i => a + s * y i) (fun i => a + s * z i) =
      s ^ n * branchingLimitProduct 2 y z := by
  unfold branchingLimitProduct
  simp_rw [branchingLimitFactor_two_affine hs a hy hi, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Extending an interval increases the one-variable endpoint variance. -/
theorem endpoint_variance_le_unit {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hax : a < x) (hxb : x < b) :
    (x - a) * (b - x) / (b - a) ≤ x * (1 - x) := by
  have hx : 0 < x := ha.trans_lt hax
  have hB : 0 < b := hx.trans hxb
  have hL : 0 < b - a := sub_pos.mpr (hax.trans hxb)
  have h₁ : (x - a) / (b - a) ≤ x / b := by
    apply (div_le_div_iff₀ hL hB).mpr
    nlinarith only [mul_nonneg ha (sub_pos.mpr hxb).le]
  have h₂ : (b - x) / b ≤ 1 - x := by
    apply (div_le_iff₀ hB).mpr
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hb)]
  calc
    _ = ((x - a) / (b - a)) * (b - x) := by ring
    _ ≤ (x / b) * (b - x) := mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hxb).le
    _ = x * ((b - x) / b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hx.le

end CBetaE

end
