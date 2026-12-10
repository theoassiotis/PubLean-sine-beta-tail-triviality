/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DixonEndpointProducts

/-! # Telescoping endpoint factors in the right-hand continuous array -/

@[expose] public section

open Finset
open scoped ENNReal

namespace CBetaE

theorem selbergEndpointParameters_const (n : ℕ) (delta : ℝ) :
    selbergEndpointParameters n delta delta delta = fun _ => delta := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp only [selbergEndpointParameters, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]

theorem absoluteVandermonde_edgeExtension {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ orderedUnitRegion n) :
    absoluteVandermonde (Continuous.edgeExtension y) =
      absoluteVandermonde y * selbergEndpointProduct 2 2 y := by
  have h := dixonUpperProduct_endpoints 1 1 1 hy
  rw [selbergEndpointParameters_const, dixonUpperProduct_const] at h
  norm_num only [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 1 = 2 by norm_num] at h
  exact h

theorem selbergEndpointProduct_diagonal_power {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ orderedUnitRegion n) (delta : ℝ) :
    selbergEndpointProduct delta delta y = (selbergEndpointProduct 2 2 y) ^ (delta - 1) := by
  simp only [selbergEndpointProduct, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [finset_prod_rpow_nonneg _ _ (fun i _ => mul_nonneg (hy.2 i).1.le (sub_pos.mpr (hy.2 i).2).le)]
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.mul_rpow (hy.2 i).1.le (sub_pos.mpr (hy.2 i).2).le).symm

theorem branchingLimitProduct_eq_vandermonde_ratio {n : ℕ} (delta : ℝ)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y) (hz : StrictAnti z)
    (hi : Continuous.Interlaces y z) :
    branchingLimitProduct delta y z = dixonCrossProduct z (fun _ => delta) y /
      (Real.Gamma delta ^ n * ((absoluteVandermonde y) ^ (delta - 1) *
        (absoluteVandermonde z) ^ (delta - 1))) := by
  rw [branchingLimitProduct_eq_symmetric_ratio delta hy.antitone hi]
  change dixonCrossProduct z (fun _ => delta) y /
      (Real.Gamma delta ^ n * (rowGapPowerProduct (delta - 1) y * rowGapPowerProduct (delta - 1) z)) = _
  rw [rowGapPowerProduct_eq_absoluteVandermonde_rpow hy, rowGapPowerProduct_eq_absoluteVandermonde_rpow hz]

/-- The endpoint edge differs from the ordinary edge by a ratio of endpoint
powers. Across an array these ratios telescope to the fixed top row. -/
theorem branchingDensity_endpoint_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {z : Fin (n + 1) → ℝ} (hz : z ∈ orderedUnitRegion (n + 1))
    {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) :
    Continuous.branchingDensity delta hd z (Continuous.edgeExtension y) =
      ENNReal.ofReal (selbergEndpointProduct delta delta z /
        (Real.Gamma delta * selbergEndpointProduct delta delta y)) *
          Continuous.branchingDensity delta hd y z := by
  have hyR := interlacingBox_mem_orderedUnitRegion hz hy
  have heS := edgeExtension_strictAnti_of_orderedUnitRegion hyR
  have hiR := Continuous.strictly_interlaces_edgeExtension hy hz.2
  have hK : 0 < selbergEndpointProduct delta delta z /
      (Real.Gamma delta * selbergEndpointProduct delta delta y) :=
    div_pos (selbergEndpointProduct_pos delta delta hz)
      (mul_pos (Real.Gamma_pos_of_pos hd) (selbergEndpointProduct_pos delta delta hyR))
  rw [branchingDensity_eq_ofReal_limit hd hz.1 hiR,
    branchingDensity_eq_ofReal_limit hd hyR.1 hy,
    ← ENNReal.ofReal_mul hK.le]
  apply congrArg ENNReal.ofReal
  rw [branchingLimitProduct_eq_vandermonde_ratio delta hz.1 heS (fun i => ⟨(hiR i).1.le, (hiR i).2.le⟩),
    branchingLimitProduct_eq_vandermonde_ratio delta hyR.1 hz.1 (fun i => ⟨(hy i).1.le, (hy i).2.le⟩)]
  have hcross : dixonCrossProduct (Continuous.edgeExtension y) (fun _ => delta) z =
      selbergEndpointProduct delta delta z * dixonCrossProduct z (fun _ => delta) y := by
    rw [← selbergEndpointParameters_const n delta]
    exact dixonCrossProduct_endpoints delta delta delta y hz
  rw [hcross, absoluteVandermonde_edgeExtension hyR,
    Real.mul_rpow (absoluteVandermonde_pos hyR.1.injective).le (selbergEndpointProduct_pos 2 2 hyR).le,
    ← selbergEndpointProduct_diagonal_power hyR delta, pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end CBetaE

end
