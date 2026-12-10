/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ResidueJacobian
public import CBetaE.DirichletIntegral
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Change of variables from interlacing rows to the Dirichlet simplex -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

/-- The entire residue change-of-variables formula. Injectivity, image and
Jacobian are proved; no normalisation assumption enters this statement. -/
theorem lintegral_residue_change_of_variables {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ w in positiveSimplex n 1, f w) =
      ∫⁻ y in interlacingBox z,
        ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
          f (interlacingResidueCoordinates z hz y) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_interlacingBox z).measurableSet
    (fun y _ => (hasFDerivAt_interlacingResidueCoordinates z hz y).hasFDerivWithinAt)
    (interlacingResidueCoordinates_injOn hz) f
  rw [image_interlacingResidueCoordinates hz] at h
  refine h.trans ?_
  apply setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet
  intro y hy
  have hinj : Function.Injective y := fun i j he => interlacing_index_eq_of_value_eq hz hy hy he
  change ENNReal.ofReal |(residueDerivative z hz y).det| * f (interlacingResidueCoordinates z hz y) =
    ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) * f (interlacingResidueCoordinates z hz y)
  rw [abs_det_residueDerivative hz hinj]

theorem simplexPowerKernel_residueCoordinates {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (a : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    simplexPowerKernel (fun i : Fin n => a i.castSucc) (a (Fin.last n)) 1
        (interlacingResidueCoordinates z hz y) =
      ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1)) := by
  have hs := sum_interlacingResidue z hz y
  rw [Fin.sum_univ_castSucc] at hs
  have hl : 1 - (∑ i : Fin n, interlacingResidue z hz y i.castSucc) =
      interlacingResidue z hz y (Fin.last n) := by linarith
  simp only [simplexPowerKernel, interlacingResidueCoordinates, hl]
  rw [Fin.prod_univ_castSucc]

/-- Dirichlet's integral transferred to the exact interlacing residue map. -/
theorem lintegral_interlacing_residue_powers {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    (∫⁻ y in interlacingBox z,
      ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
        ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1))) =
      ENNReal.ofReal ((∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)) := by
  let f := simplexPowerKernel (fun i : Fin n => a i.castSucc) (a (Fin.last n)) 1
  have h := lintegral_residue_change_of_variables hz f
  have he : (∫⁻ y in interlacingBox z,
      ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
        ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1))) =
      ∫⁻ w in positiveSimplex n 1, f w := by
    rw [h]
    apply setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet
    intro y _
    change ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
        ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1)) =
      ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) * f (interlacingResidueCoordinates z hz y)
    rw [show f (interlacingResidueCoordinates z hz y) =
      ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1)) from
        simplexPowerKernel_residueCoordinates hz a y]
  rw [he, lintegral_dirichlet_simplex n (fun i => a i.castSucc)
    (fun i => ha i.castSucc) (a (Fin.last n)) (ha (Fin.last n)) 1 (by norm_num)]
  simp only [Real.one_rpow, one_mul]
  rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]

end CBetaE

end
