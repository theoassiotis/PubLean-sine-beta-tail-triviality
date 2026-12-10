/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingBaseBounds

/-! # Parameter comparison for the continuous density on its strict domain -/

@[expose] public section

namespace CBetaE

theorem finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem branchingLimitFactor_eq_base_power {n : ℕ} (delta : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) (i j : Fin n) :
    branchingLimitFactor delta y z i j =
      (branchingLimitFactor 2 y z i j) ^ (delta - 1) /
        (if i = j then Real.Gamma delta else 1) := by
  by_cases hij : i ≤ j
  · have hA : 0 ≤ y i - z j.succ := sub_nonneg.mpr ((hi j).1.le.trans (hy.antitone hij))
    have hB : 0 ≤ z i.castSucc - y j := sub_nonneg.mpr ((hy.antitone hij).trans (hi i).2.le)
    have hE : 0 ≤ z i.castSucc - z j.succ :=
      sub_nonneg.mpr (((hi j).1.le.trans (hy.antitone hij)).trans (hi i).2.le)
    let D : ℝ := if i = j then 1 else y i - y j
    have hD : 0 ≤ D := by
      dsimp [D]; split_ifs with he
      · exact zero_le_one
      · exact (sub_pos.mpr (hy (lt_of_le_of_ne hij he))).le
    have hbase : branchingLimitFactor 2 y z i j =
        ((y i - z j.succ) / D) * ((z i.castSucc - y j) / (z i.castSucc - z j.succ)) := by
      norm_num [branchingLimitFactor, D, hij, Real.Gamma_two]
    rw [hbase, Real.mul_rpow (div_nonneg hA hD) (div_nonneg hB hE),
      Real.div_rpow hA hD, Real.div_rpow hB hE]
    by_cases he : i = j
    · simp only [branchingLimitFactor, ite_eq_left hij, ite_eq_left he, D, Real.one_rpow, div_one]
      simp only [div_eq_mul_inv]
      ring
    · simp only [branchingLimitFactor, ite_eq_left hij, ite_eq_right he, D, div_one]
  · have he : i ≠ j := fun h => hij h.le
    simp only [branchingLimitFactor, ite_eq_right hij, ite_eq_right he, Real.one_rpow, div_one]

theorem branchingLimitFactor_two_nonneg {n : ℕ} {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hy : StrictAnti y) (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) (i j : Fin n) :
    0 ≤ branchingLimitFactor 2 y z i j := by
  unfold branchingLimitFactor
  split_ifs with hij he
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
      ((hi j).1.le.trans (hy.antitone hij))) _) (Real.Gamma_pos_of_pos (by norm_num)).le)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ((hy.antitone hij).trans (hi i).2.le)) _)
        (Real.rpow_nonneg (sub_nonneg.mpr
          (((hi j).1.le.trans (hy.antitone hij)).trans (hi i).2.le)) _))
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
      ((hi j).1.le.trans (hy.antitone hij))) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (hy.antitone hij)) _))
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ((hy.antitone hij).trans (hi i).2.le)) _)
        (Real.rpow_nonneg (sub_nonneg.mpr
          (((hi j).1.le.trans (hy.antitone hij)).trans (hi i).2.le)) _))
  · exact zero_le_one

/-- Exact power dependence on the parameter, with the Gamma normaliser separated. -/
theorem branchingLimitProduct_eq_base_power {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    Real.Gamma delta ^ n * branchingLimitProduct delta y z =
      (branchingLimitProduct 2 y z) ^ (delta - 1) := by
  have hp : (branchingLimitProduct 2 y z) ^ (delta - 1) =
      ∏ i : Fin n, ∏ j : Fin n, (branchingLimitFactor 2 y z i j) ^ (delta - 1) := by
    unfold branchingLimitProduct
    rw [finset_prod_rpow_nonneg _ _
      (fun i _ => Finset.prod_nonneg (fun j _ => branchingLimitFactor_two_nonneg hy hi i j))]
    apply Finset.prod_congr rfl
    intro i _
    exact finset_prod_rpow_nonneg _ _ (fun j _ => branchingLimitFactor_two_nonneg hy hi i j) _
  have hgamma : (∏ i : Fin n, ∏ j : Fin n,
      if i = j then Real.Gamma delta else 1) = Real.Gamma delta ^ n := by
    simp [Finset.prod_ite_eq]
  rw [hp]
  unfold branchingLimitProduct
  simp_rw [branchingLimitFactor_eq_base_power delta hy hi, Finset.prod_div_distrib]
  rw [hgamma, mul_div_cancel₀ _ (pow_pos (Real.Gamma_pos_of_pos hd) n).ne']

/-- The comparison underlying Lemma 3.2, on strict arrays where the printed
quotients are well-defined. Boundary conventions are handled separately. -/
theorem branchingDensity_parameter_comparison_strict {n : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    Real.Gamma delta ^ n * (Continuous.branchingDensity delta hd y z).toReal ≤
      Real.Gamma delta' ^ n * (Continuous.branchingDensity delta' hd' y z).toReal := by
  rw [branchingDensity_toReal_eq_limit hd hy hi, branchingDensity_toReal_eq_limit hd' hy hi,
    branchingLimitProduct_eq_base_power hd hy hi, branchingLimitProduct_eq_base_power hd' hy hi]
  exact Real.rpow_le_rpow_of_exponent_ge (branchingLimitProduct_pos (by norm_num) hy hi)
    (branchingLimitProduct_two_le_one hy hi hy1 hz0) (by linarith)

end CBetaE

end
