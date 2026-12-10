/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.EndpointBranchingDensity
public import CBetaE.OrbitalArrayIntegral

/-! # Normalisation of the endpoint-extended right-hand array -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

noncomputable def rightOrbitalArrayIntegral (delta : ℝ) (hd : 0 < delta) :
    (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | m + 1, z => ∫⁻ y in interlacingBox z,
      rightOrbitalArrayIntegral delta hd m y * Continuous.branchingDensity delta hd z (Continuous.edgeExtension y)

noncomputable def rightOrbitalArrayConstant (delta : ℝ) (m : ℕ) : ℝ :=
  (∏ i : Fin m, Real.Gamma (((i.val : ℝ) + 1) * delta))⁻¹

theorem rightOrbitalArrayConstant_pos {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    0 < rightOrbitalArrayConstant delta m :=
  inv_pos.mpr (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (mul_pos (by positivity) hd))

theorem rightOrbitalArrayConstant_succ (delta : ℝ) (m : ℕ) :
    rightOrbitalArrayConstant delta (m + 1) =
      rightOrbitalArrayConstant delta m * (Real.Gamma ((m + 1 : ℕ) * delta))⁻¹ := by
  unfold rightOrbitalArrayConstant
  rw [Fin.prod_univ_castSucc, mul_inv]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]

/-- The right-array orbital-beta normalisation, with the exact endpoint powers
and Gamma factor from the source display used in Lemma 3.5. -/
theorem rightOrbitalArrayIntegral_eq {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    ∀ z : Fin m → ℝ, z ∈ orderedUnitRegion m → rightOrbitalArrayIntegral delta hd m z =
      ENNReal.ofReal (rightOrbitalArrayConstant delta m * (absoluteVandermonde z) ^ delta *
        selbergEndpointProduct delta delta z) := by
  induction m with
  | zero =>
    intro z _
    simp [rightOrbitalArrayIntegral, rightOrbitalArrayConstant, absoluteVandermonde, selbergEndpointProduct]
  | succ m ih =>
    intro z hz
    have hC := rightOrbitalArrayConstant_pos hd m
    have hE := selbergEndpointProduct_pos delta delta hz
    have hG := Real.Gamma_pos_of_pos hd
    have hK : 0 < rightOrbitalArrayConstant delta m * selbergEndpointProduct delta delta z / Real.Gamma delta :=
      div_pos (mul_pos hC hE) hG
    change (∫⁻ y in interlacingBox z, rightOrbitalArrayIntegral delta hd m y *
      Continuous.branchingDensity delta hd z (Continuous.edgeExtension y)) = _
    calc
      _ = ∫⁻ y in interlacingBox z,
          ENNReal.ofReal (rightOrbitalArrayConstant delta m * selbergEndpointProduct delta delta z / Real.Gamma delta) *
            (ENNReal.ofReal ((absoluteVandermonde y) ^ delta) * Continuous.branchingDensity delta hd y z) := by
        apply setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet
        intro y hy
        have hyR := interlacingBox_mem_orderedUnitRegion hz hy
        have hEy := selbergEndpointProduct_pos delta delta hyR
        have hY := absoluteVandermonde_pos hyR.1.injective
        change rightOrbitalArrayIntegral delta hd m y *
            Continuous.branchingDensity delta hd z (Continuous.edgeExtension y) =
          ENNReal.ofReal (rightOrbitalArrayConstant delta m * selbergEndpointProduct delta delta z / Real.Gamma delta) *
            (ENNReal.ofReal ((absoluteVandermonde y) ^ delta) * Continuous.branchingDensity delta hd y z)
        rw [ih y hyR, branchingDensity_endpoint_identity hd hz hy, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hY _)) hEy).le,
          ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
        apply congrArg (fun r : ℝ => ENNReal.ofReal r * Continuous.branchingDensity delta hd y z)
        field_simp [hEy.ne', hG.ne']
      _ = ENNReal.ofReal (rightOrbitalArrayConstant delta m * selbergEndpointProduct delta delta z / Real.Gamma delta) *
          ENNReal.ofReal ((Real.Gamma delta / Real.Gamma ((m + 1 : ℕ) * delta)) *
            (absoluteVandermonde z) ^ delta) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_branchingDensity_vandermonde hd hz.1]
      _ = _ := by
        rw [← ENNReal.ofReal_mul hK.le, rightOrbitalArrayConstant_succ]
        apply congrArg ENNReal.ofReal
        field_simp [hG.ne']

end CBetaE

end
