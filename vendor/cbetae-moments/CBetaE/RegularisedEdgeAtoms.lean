/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.EdgeGapAtoms
public import CBetaE.RegularisedScaling
public import CBetaE.BranchingProductBounds
public import CBetaE.BranchingDensityLimit

/-! # The exact regularised discrete edge as an affine-power product -/

@[expose] public section

namespace CBetaE.Continuous

theorem regularised_edgeAtom_block {E : Type*} [AddCommGroup E] [Module ℝ E] {n N : ℕ}
    (hN : 0 < N) (delta : ℝ) (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (hmu : Antitone mu) (hi : CBetaE.Interlaces mu lam)
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : ∀ i, y i x = (mu i : ℝ) / N) (hz : ∀ i, z i x = (lam i : ℝ) / N) (i j : Fin n) :
    (∏ b : Bool, ∏ c : Bool,
      (edgeGap y z (i, j, b, c) x + 1 / N) ^ (edgePower delta (i, j, b, c))) =
      (if i ≤ j then regularisedBranchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
        else 1) / (if i = j then (N : ℝ) ^ (delta - 1) else 1) := by
  have hNp : (0 : ℝ) < N := by positivity
  simp only [Fintype.prod_bool]
  by_cases hij : i ≤ j
  · have h1 : lam j.succ ≤ mu i := (hi j).1.trans (hmu hij)
    have h2 : mu j ≤ lam i.castSucc := (hmu hij).trans (hi i).2
    have h3 : lam j.succ ≤ lam i.castSucc := h1.trans (hi i).2
    by_cases he : i = j
    · subst j
      simp only [edgeGap, edgePower, le_refl, lt_self_iff_false, ite_true, ite_false,
        AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, Real.rpow_zero, one_mul, hy, hz]
      rw [scaled_nat_gap_add_one h3, scaled_nat_gap_add_one (hi i).2,
        scaled_nat_gap_add_one (hi i).1, show 1 - delta = -(delta - 1) by ring]
      rw [three_scaled_gap_powers (delta - 1) (by positivity) (by positivity) (by positivity) hNp]
      simp only [regularisedBranchFactor, regularisedGap, Nat.sub_self, Nat.cast_zero,
        zero_add, Real.one_rpow, div_one]
      ring
    · have hlt : i < j := lt_of_le_of_ne hij he
      simp only [edgeGap, edgePower, ite_eq_left hij, ite_eq_left hlt, ite_eq_right he,
        AffineMap.coe_sub, Pi.sub_apply, hy, hz, div_one]
      rw [scaled_nat_gap_add_one (hmu hij), scaled_nat_gap_add_one h3,
        scaled_nat_gap_add_one h2, scaled_nat_gap_add_one h1,
        show 1 - delta = -(delta - 1) by ring]
      rw [mul_comm (((((mu i - mu j : ℕ) : ℝ) + 1) / N) ^ (-(delta - 1)))
        (((((lam i.castSucc - lam j.succ : ℕ) : ℝ) + 1) / N) ^ (-(delta - 1)))]
      rw [four_scaled_gap_powers (delta - 1) (by positivity) (by positivity)
        (by positivity) (by positivity) hNp]
      rfl
  · have he : i ≠ j := fun h => hij h.le
    have hlt : ¬ i < j := fun h => hij h.le
    simp only [edgeGap, edgePower, ite_eq_right hij, ite_eq_right he, ite_eq_right hlt,
      AffineMap.const_apply, Real.rpow_zero, one_mul, div_one]

theorem regularised_edgeAtom_product {E : Type*} [AddCommGroup E] [Module ℝ E] {n N : ℕ}
    (hN : 0 < N) (delta : ℝ) (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (hmu : Antitone mu) (hi : CBetaE.Interlaces mu lam)
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : ∀ i, y i x = (mu i : ℝ) / N) (hz : ∀ i, z i x = (lam i : ℝ) / N) :
    regularisedAffinePowerProduct (edgeGap y z) (edgePower delta) (1 / N) x =
      regularisedBranchingProduct delta mu lam / (N : ℝ) ^ ((n : ℝ) * (delta - 1)) := by
  unfold regularisedAffinePowerProduct
  simp only [Fintype.prod_prod_type]
  simp_rw [regularised_edgeAtom_block hN delta mu lam hmu hi y z x hy hz,
    Finset.prod_div_distrib]
  have hd : (∏ i : Fin n, ∏ j : Fin n, if i = j then (N : ℝ) ^ (delta - 1) else 1) =
      ((N : ℝ) ^ (delta - 1)) ^ n := by simp [Finset.prod_ite_eq]
  rw [hd, denominator_edge_degree]
  rfl

end CBetaE.Continuous

end
