/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensityGradient
public import CBetaE.TorusCoordinateIntegration
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integration by parts for the actual CbetaE density on the full torus -/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace CBetaE

theorem integrable_cbetaDensityGradient {n : ℕ} {delta : ℝ} (hd : 0 < delta) (i : Fin n) :
    Integrable (cbetaDensityGradient delta i) (torusMeasure n) :=
  integrable_torus_of_uniform_section_bound i _ (measurable_cbetaDensityGradient hd i)
    (cbetaDensityGradientBound n delta i) (fun theta => integrable_cbetaDensityGradient_section hd theta i)
    (fun theta => integral_norm_cbetaDensityGradient_section_le hd theta i)

theorem integrable_cbetaDensityGradient_mul {n : ℕ} {delta : ℝ} (hd : 0 < delta) (i : Fin n)
    (g : (Fin n → Angle) → ℂ) (hg : Continuous g) :
    Integrable (fun theta => (cbetaDensityGradient delta i theta : ℂ) * g theta) (torusMeasure n) := by
  have hi := (integrableOn_univ.mpr (integrable_cbetaDensityGradient hd i).ofReal).mul_continuousOn
    hg.continuousOn isCompact_univ
  exact integrableOn_univ.mp hi

theorem integral_cbetaDensity_angle_section_parts {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n)
    (g g' : (Fin n → Angle) → ℂ) (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g (Function.update theta i (x : Angle)))
      (g' (Function.update theta i (t : Angle))) t) :
    (∫ t, (cbetaDensityGradient delta i (Function.update theta i t) : ℂ) *
      g (Function.update theta i t) ∂angleMeasure) =
      -(∫ t, (cbetaDensity (2 * delta) (by positivity) (Function.update theta i t) : ℂ) *
        g' (Function.update theta i t) ∂angleMeasure) := by
  have hc : Continuous (fun t : ℝ => Function.update theta i (t : Angle)) :=
    continuous_const.update i (AddCircle.continuous_mk' (1 : ℝ))
  rw [angleMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp_rw [cbetaDensityGradient_update_coe]
  exact integral_cbetaDensity_slice_parts hd theta i
    (fun t => g (Function.update theta i (t : Angle)))
    (fun t => g' (Function.update theta i (t : Angle))) 0
    (hg.comp hc) (hg'.comp hc) hderiv (by simp only [zero_add, AddCircle.coe_period, AddCircle.coe_zero])

/-- A coordinate integration-by-parts formula with all density integrability
and collision-boundary obligations proved for every delta>0. -/
theorem integral_cbetaDensity_parts {n : ℕ} {delta : ℝ} (hd : 0 < delta) (i : Fin n)
    (g g' : (Fin n → Angle) → ℂ) (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ (theta : Fin n → Angle) (t : ℝ),
      HasDerivAt (fun x : ℝ => g (Function.update theta i (x : Angle)))
        (g' (Function.update theta i (t : Angle))) t) :
    (∫ theta, (cbetaDensityGradient delta i theta : ℂ) * g theta ∂torusMeasure n) =
      -(∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) * g' theta ∂torusMeasure n) := by
  have hiD : Integrable (fun theta => (cbetaDensityGradient delta i theta : ℂ)) (torusMeasure n) :=
    (integrable_cbetaDensityGradient hd i).ofReal
  have hi₁ : Integrable (fun theta => (cbetaDensityGradient delta i theta : ℂ) * g theta)
      (torusMeasure n) := by
    have h := (integrableOn_univ.mpr hiD).mul_continuousOn hg.continuousOn isCompact_univ
    exact integrableOn_univ.mp h
  have hi₂ : Integrable (fun theta => (cbetaDensity (2 * delta) (by positivity) theta : ℂ) * g' theta)
      (torusMeasure n) := by
    exact ((Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))).mul hg').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := integral_torus_eq_zero_of_sections i _ (hi₁.add hi₂) (fun theta => by
    have hi₁s : IntegrableOn (fun t : Angle =>
        (cbetaDensityGradient delta i (Function.update theta i t) : ℂ) * g (Function.update theta i t))
        Set.univ angleMeasure := (integrableOn_univ.mpr
      (integrable_cbetaDensityGradient_section hd theta i).ofReal).mul_continuousOn
        (hg.comp (continuous_const.update i continuous_id)).continuousOn isCompact_univ
    have hi₂s : Integrable (fun t : Angle =>
        (cbetaDensity (2 * delta) (by positivity) (Function.update theta i t) : ℂ) *
          g' (Function.update theta i t)) angleMeasure :=
      (((Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))).mul hg').comp
        (continuous_const.update i continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [Pi.add_apply]
    rw [integral_add (integrableOn_univ.mp hi₁s) hi₂s,
      integral_cbetaDensity_angle_section_parts hd theta i g g' hg hg' (hderiv theta)]
    exact neg_add_cancel _)
  simp only [Pi.add_apply] at hz
  rw [integral_add hi₁ hi₂] at hz
  linear_combination hz

end CBetaE

end
