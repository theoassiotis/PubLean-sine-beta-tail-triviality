/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingContinuousIdentity

                                                                                   

@[expose] public section

open scoped ENNReal

namespace CBetaE

noncomputable def rowGapPowerProduct {n : ℕ} (p : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then (y i - y j) ^ p else 1

theorem rowGapPowerProduct_pos {n : ℕ} (p : ℝ) {y : Fin n → ℝ} (hy : StrictAnti y) :
    0 < rowGapPowerProduct p y := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · exact Real.rpow_pos_of_pos (sub_pos.mpr (hy hij)) _
  · exact zero_lt_one

theorem rowGapPowerProduct_neg {n : ℕ} (p : ℝ) {y : Fin n → ℝ} (hy : Antitone y) :
    rowGapPowerProduct (-p) y = (rowGapPowerProduct p y)⁻¹ := by
  unfold rowGapPowerProduct
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with hij
  · exact Real.rpow_neg (sub_nonneg.mpr (hy hij.le)) p
  · exact inv_one.symm

theorem ofReal_rowGapPowerProduct {n : ℕ} (p : ℝ) {y : Fin n → ℝ} (hy : StrictAnti y) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then (ENNReal.ofReal (y i - y j)) ^ p else 1) =
        ENNReal.ofReal (rowGapPowerProduct p y) := by
  have hnonneg (i j : Fin n) : 0 ≤ (if i < j then (y i - y j) ^ p else 1) := by
    split_ifs with hij
    · exact (Real.rpow_pos_of_pos (sub_pos.mpr (hy hij)) _).le
    · exact zero_le_one
  symm
  rw [rowGapPowerProduct, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => Finset.prod_nonneg (fun j _ => hnonneg i j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hnonneg i j)]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with hij
  · exact (ENNReal.ofReal_rpow_of_pos (sub_pos.mpr (hy hij))).symm
  · exact ENNReal.ofReal_one

theorem ofReal_crossGapPowerProduct {n : ℕ} (p : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    (∏ i : Fin (n + 1), ∏ j : Fin n, (ENNReal.ofReal |z i - y j|) ^ p) =
      ENNReal.ofReal (∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ p) := by
  have hnonneg (i : Fin (n + 1)) (j : Fin n) : 0 ≤ |z i - y j| ^ p :=
    (Real.rpow_pos_of_pos (strictly_interlacing_cross_gap_pos hi i j) _).le
  symm
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => hnonneg i j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hnonneg i j)]
  apply Finset.prod_congr rfl
  intro j _
  exact (ENNReal.ofReal_rpow_of_pos (strictly_interlacing_cross_gap_pos hi i j)).symm

                                                                          
                                                          
theorem branchingDensity_eq_ofReal_limit {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    Continuous.branchingDensity delta hd y z = ENNReal.ofReal (branchingLimitProduct delta y z) := by
  have hz := strictly_interlacing_upper_strictAnti hi
  have hGamma := Real.Gamma_pos_of_pos hd
  have hg : 0 < Real.Gamma delta ^ n := pow_pos hGamma _
  have hcross : 0 < ∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ (delta - 1) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Real.rpow_pos_of_pos (strictly_interlacing_cross_gap_pos hi i j) _
  have hupper := rowGapPowerProduct_pos (1 - delta) hz
  have hweak : Continuous.Interlaces y z := fun i => ⟨(hi i).1.le, (hi i).2.le⟩
  unfold Continuous.branchingDensity
  rw [ofReal_crossGapPowerProduct (delta - 1) hi,
    ofReal_rowGapPowerProduct (1 - delta) hz, ofReal_rowGapPowerProduct (1 - delta) hy,
    ← ENNReal.ofReal_pow hGamma.le, ← ENNReal.ofReal_inv_of_pos hg,
    ← ENNReal.ofReal_mul (inv_pos.mpr hg).le,
    ← ENNReal.ofReal_mul (mul_pos (inv_pos.mpr hg) hcross).le,
    ← ENNReal.ofReal_mul (mul_pos (mul_pos (inv_pos.mpr hg) hcross) hupper).le]
  rw [show 1 - delta = -(delta - 1) by ring,
    rowGapPowerProduct_neg _ hz.antitone, rowGapPowerProduct_neg _ hy.antitone,
    branchingLimitProduct_eq_symmetric_ratio delta hy.antitone hweak]
  apply congrArg ENNReal.ofReal
  change (Real.Gamma delta ^ n)⁻¹ *
      (∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ (delta - 1)) *
      (rowGapPowerProduct (delta - 1) z)⁻¹ * (rowGapPowerProduct (delta - 1) y)⁻¹ =
    (∏ i : Fin (n + 1), ∏ j : Fin n, |z i - y j| ^ (delta - 1)) /
      (Real.Gamma delta ^ n *
        (rowGapPowerProduct (delta - 1) y * rowGapPowerProduct (delta - 1) z))
  simp only [div_eq_mul_inv, mul_inv]
  ring

end CBetaE

end
