/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FiniteCoordinateTonelli
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The Lebesgue Jacobian of a positive finite-coordinate dilation -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE

/-- Nonnegative integration under a scalar dilation, without an integrability
premise. The n=0 case retains its unit Jacobian. -/
theorem lintegral_pi_dilate {n : ℕ} {L : ℝ} (hL : 0 < L) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ v, f v) = ENNReal.ofReal (L ^ n) * ∫⁻ u, f (L • u) := by
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hL.ne').unit :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ)).toMeasurableEquiv
  have h := lintegral_map_equiv f e (μ := volume)
  have he : (fun u : Fin n → ℝ => L • u) = e := rfl
  rw [← he, Measure.map_addHaar_smul volume hL.ne', lintegral_smul_measure] at h
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hL n))] at h
  rw [← h]
  change (∫⁻ v, f v) = ENNReal.ofReal (L ^ n) * (ENNReal.ofReal ((L ^ n)⁻¹) * ∫⁻ v, f v)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hL n).le,
    mul_inv_cancel₀ (pow_pos hL n).ne', ENNReal.ofReal_one, one_mul]

end CBetaE

end
