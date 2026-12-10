/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DixonAndersonIntegral
public import CBetaE.BranchingDensityBound

/-! # Integrating one continuous branching edge against its Vandermonde weight -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

theorem absoluteVandermonde_rpow {n : ℕ} (x : Fin n → ℝ) (p : ℝ) :
    (absoluteVandermonde x) ^ p =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ p else 1 := by
  unfold absoluteVandermonde
  have hn (i j : Fin n) : 0 ≤ (if i < j then |x i - x j| else 1) := by
    split_ifs; exact abs_nonneg _; exact zero_le_one
  rw [finset_prod_rpow_nonneg _ _ (fun i _ => Finset.prod_nonneg (fun j _ => hn i j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [finset_prod_rpow_nonneg _ _ (fun j _ => hn i j)]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp only [Real.one_rpow]

theorem rowGapPowerProduct_eq_absoluteVandermonde_rpow {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictAnti x) (p : ℝ) : rowGapPowerProduct p x = (absoluteVandermonde x) ^ p := by
  rw [absoluteVandermonde_rpow]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij, abs_of_pos (sub_pos.mpr (hx hij))]
  · simp only [ite_eq_right hij]

theorem dixonUpperProduct_const {n : ℕ} (z : Fin n → ℝ) (delta : ℝ) :
    dixonUpperProduct z (fun _ => delta) = (absoluteVandermonde z) ^ (2 * delta - 1) := by
  rw [absoluteVandermonde_rpow]
  unfold dixonUpperProduct
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [show delta + delta - 1 = 2 * delta - 1 by ring]

theorem branchingDensity_vandermonde_weight {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {z : Fin (n + 1) → ℝ} (hz : StrictAnti z) {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) :
    ENNReal.ofReal ((absoluteVandermonde y) ^ delta) * Continuous.branchingDensity delta hd y z =
      ENNReal.ofReal ((Real.Gamma delta ^ n * (absoluteVandermonde z) ^ (delta - 1))⁻¹) *
        ENNReal.ofReal (absoluteVandermonde y * dixonCrossProduct z (fun _ => delta) y) := by
  have hyS := strictly_interlacing_lower_strictAnti hy
  have hY : 0 < absoluteVandermonde y := absoluteVandermonde_pos hyS.injective
  have hZ : 0 < absoluteVandermonde z := absoluteVandermonde_pos hz.injective
  have hG : 0 < Real.Gamma delta ^ n := pow_pos (Real.Gamma_pos_of_pos hd) n
  rw [branchingDensity_eq_ofReal_limit hd hyS hy,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hY _).le,
    ← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hG (Real.rpow_pos_of_pos hZ _))).le]
  apply congrArg ENNReal.ofReal
  rw [branchingLimitProduct_eq_symmetric_ratio delta hyS.antitone (fun i => ⟨(hy i).1.le, (hy i).2.le⟩)]
  change (absoluteVandermonde y) ^ delta *
      (dixonCrossProduct z (fun _ => delta) y /
        (Real.Gamma delta ^ n * (rowGapPowerProduct (delta - 1) y * rowGapPowerProduct (delta - 1) z))) = _
  rw [rowGapPowerProduct_eq_absoluteVandermonde_rpow hyS,
    rowGapPowerProduct_eq_absoluteVandermonde_rpow hz]
  have hp : (absoluteVandermonde y) ^ delta = absoluteVandermonde y * (absoluteVandermonde y) ^ (delta - 1) := by
    calc
      _ = (absoluteVandermonde y) ^ ((1 : ℝ) + (delta - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hY, Real.rpow_one]
  rw [hp]
  field_simp [hG.ne', (Real.rpow_pos_of_pos hY (delta - 1)).ne',
    (Real.rpow_pos_of_pos hZ (delta - 1)).ne']

/-- The one-level orbital-beta recursion, for every positive delta and strictly
ordered upper row. It is a consequence of the proved Dixon-Anderson integral. -/
theorem lintegral_branchingDensity_vandermonde {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {z : Fin (n + 1) → ℝ} (hz : StrictAnti z) :
    (∫⁻ y in interlacingBox z, ENNReal.ofReal ((absoluteVandermonde y) ^ delta) *
      Continuous.branchingDensity delta hd y z) =
      ENNReal.ofReal ((Real.Gamma delta / Real.Gamma ((n + 1 : ℕ) * delta)) *
        (absoluteVandermonde z) ^ delta) := by
  have hZ : 0 < absoluteVandermonde z := absoluteVandermonde_pos hz.injective
  have hG : 0 < Real.Gamma delta ^ n := pow_pos (Real.Gamma_pos_of_pos hd) n
  have he : (∫⁻ y in interlacingBox z, ENNReal.ofReal ((absoluteVandermonde y) ^ delta) *
      Continuous.branchingDensity delta hd y z) =
      ENNReal.ofReal ((Real.Gamma delta ^ n * (absoluteVandermonde z) ^ (delta - 1))⁻¹) *
        ∫⁻ y in interlacingBox z, ENNReal.ofReal (absoluteVandermonde y * dixonCrossProduct z (fun _ => delta) y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet
      (fun _ hy => branchingDensity_vandermonde_weight hd hz hy)
  rw [he, lintegral_dixon_anderson hz (fun _ => delta) (fun _ => hd), dixonUpperProduct_const,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hG (Real.rpow_pos_of_pos hZ _))).le]
  apply congrArg ENNReal.ofReal
  have hp : (absoluteVandermonde z) ^ (2 * delta - 1) =
      (absoluteVandermonde z) ^ (delta - 1) * (absoluteVandermonde z) ^ delta := by
    rw [← Real.rpow_add hZ]; congr 1; ring
  rw [hp, pow_succ]
  field_simp [hG.ne', (Real.rpow_pos_of_pos hZ (delta - 1)).ne',
    (Real.Gamma_pos_of_pos (mul_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hd)).ne']

end CBetaE

end
