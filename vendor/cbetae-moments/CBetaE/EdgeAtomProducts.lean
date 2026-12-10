/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.EdgeGapAtoms
public import CBetaE.BranchingDensityLimit
import Mathlib.Tactic.Ring

/-! # Exact affine-atom product for the continuous edge density -/

@[expose] public section

namespace CBetaE.Continuous

theorem edgeAtom_block_product {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (delta : ℝ) (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : Antitone (fun i => y i x)) (hi : Interlaces (fun i => y i x) (fun i => z i x))
    (i j : Fin n) :
    (∏ b : Bool, ∏ c : Bool, (edgeGap y z (i, j, b, c) x) ^ (edgePower delta (i, j, b, c))) =
      if i ≤ j then
        ((y i x - z j.succ x) ^ (delta - 1) /
          (if i = j then 1 else (y i x - y j x) ^ (delta - 1))) *
        ((z i.castSucc x - y j x) ^ (delta - 1) /
          (z i.castSucc x - z j.succ x) ^ (delta - 1)) else 1 := by
  rw [Fintype.prod_bool]
  simp only [Fintype.prod_bool]
  by_cases hij : i ≤ j
  · have hE : 0 ≤ z i.castSucc x - z j.succ x :=
      sub_nonneg.mpr (((hi j).1.trans (hy hij)).trans (hi i).2)
    by_cases he : i = j
    · subst j
      simp only [edgeGap, edgePower, le_refl, lt_self_iff_false, ite_true, ite_false,
        AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, Real.rpow_zero, div_one]
      rw [show 1 - delta = -(delta - 1) by ring, Real.rpow_neg hE]
      ring
    · have hlt : i < j := lt_of_le_of_ne hij he
      have hD : 0 ≤ y i x - y j x := sub_nonneg.mpr (hy hij)
      simp only [edgeGap, edgePower, ite_eq_left hij, ite_eq_left hlt, ite_eq_right he,
        AffineMap.coe_sub, Pi.sub_apply]
      rw [show 1 - delta = -(delta - 1) by ring, Real.rpow_neg hE, Real.rpow_neg hD]
      simp only [div_eq_mul_inv]
      ring
  · have hlt : ¬ i < j := fun h => hij h.le
    simp only [edgeGap, edgePower, ite_eq_right hij, ite_eq_right hlt,
      AffineMap.const_apply, Real.rpow_zero, mul_one]

/-- The signed affine-atom product is the symmetric cross-gap ratio without the
fixed Gamma normaliser. No affine gap is structurally zero. -/
theorem edgeAtom_product_eq_ratio {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (delta : ℝ) (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : Antitone (fun i => y i x)) (hi : Interlaces (fun i => y i x) (fun i => z i x)) :
    affinePowerProduct (edgeGap y z) (edgePower delta) x =
      (∏ i : Fin (n + 1), ∏ j : Fin n, |z i x - y j x| ^ (delta - 1)) /
        (rowGapPowerProduct (delta - 1) (fun i => y i x) *
          rowGapPowerProduct (delta - 1) (fun i => z i x)) := by
  unfold affinePowerProduct
  simp only [Fintype.prod_prod_type]
  simp_rw [edgeAtom_block_product delta y z x hy hi]
  rw [triangular_ratio_product, one_pow, one_mul,
    ← interlacing_cross_product (delta - 1) hy hi,
    ← upper_pair_prod_eq_triangular (fun i j => (z i x - z j x) ^ (delta - 1))]
  rfl

theorem edgeAtom_product_eq_limit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {delta : ℝ} (hd : 0 < delta)
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : StrictAnti (fun i => y i x))
    (hi : ∀ i, z i.succ x < y i x ∧ y i x < z i.castSucc x) :
    affinePowerProduct (edgeGap y z) (edgePower delta) x =
      Real.Gamma delta ^ n * branchingLimitProduct delta (fun i => y i x) (fun i => z i x) := by
  have hweak : Interlaces (fun i => y i x) (fun i => z i x) :=
    fun i => ⟨(hi i).1.le, (hi i).2.le⟩
  rw [edgeAtom_product_eq_ratio delta y z x hy.antitone hweak,
    branchingLimitProduct_eq_symmetric_ratio delta hy.antitone hweak]
  have hg := (pow_pos (Real.Gamma_pos_of_pos hd) n).ne'
  change _ = Real.Gamma delta ^ n *
    ((∏ i : Fin (n + 1), ∏ j : Fin n, |z i x - y j x| ^ (delta - 1)) /
      (Real.Gamma delta ^ n *
        (rowGapPowerProduct (delta - 1) (fun i => y i x) *
          rowGapPowerProduct (delta - 1) (fun i => z i x))))
  rw [← mul_div_assoc, mul_div_mul_left _ _ hg]

end CBetaE.Continuous

end
