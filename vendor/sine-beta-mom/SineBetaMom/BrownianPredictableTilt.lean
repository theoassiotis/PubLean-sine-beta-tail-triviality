module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SineBetaMom

/-- The normalized exponential tilt of a scalar centered Gaussian. -/
noncomputable def gaussianScalarTilt (v : ℝ≥0) (θ z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ*z - (v : ℝ)*θ^2/2))

theorem measurable_gaussianScalarTilt (v : ℝ≥0) (θ : ℝ) : Measurable (gaussianScalarTilt v θ) := by
  unfold gaussianScalarTilt
  fun_prop

/-- Completing the square changes the mean to `v*θ` and preserves the
variance. For variance zero the exponential tilt equals one on the atom. -/
theorem gaussianReal_withDensity_scalarTilt (v : ℝ≥0) (θ : ℝ) :
    (gaussianReal 0 v).withDensity (gaussianScalarTilt v θ) =
      gaussianReal ((v : ℝ)*θ) v := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, dirac_withDensity, gaussianScalarTilt]
  · simp only [gaussianReal_of_var_ne_zero _ hv]
    rw [← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_gaussianScalarTilt v θ)]
    congr 1
    funext z
    change ENNReal.ofReal (gaussianPDFReal 0 v z) * ENNReal.ofReal (Real.exp (θ*z-(v:ℝ)*θ^2/2)) =
      ENNReal.ofReal (gaussianPDFReal ((v:ℝ)*θ) v z)
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v z)]
    congr 1
    unfold gaussianPDFReal
    rw [sub_zero, mul_assoc, ← Real.exp_add]
    have hvR : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
    congr 2
    field_simp [hvR]
    ring

/-- The normalized exponential tilt of a planar centered Gaussian with
covariance `v I`. -/
noncomputable def gaussianPlanarTilt (v : ℝ≥0) (θ z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ.1*z.1 + θ.2*z.2 - (v : ℝ)*(θ.1^2 + θ.2^2)/2))

theorem measurable_gaussianPlanarTilt {Ω : Type*} [MeasurableSpace Ω]
    (v : ℝ≥0) {θ Z : Ω → ℝ × ℝ} (hθ : Measurable θ) (hZ : Measurable Z) :
    Measurable (fun ω => gaussianPlanarTilt v (θ ω) (Z ω)) := by
  unfold gaussianPlanarTilt
  fun_prop

/-- The increment after subtracting its mean under the exponential tilt. -/
def gaussianRecenter (v : ℝ≥0) (θ z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - (v : ℝ)*θ.1, z.2 - (v : ℝ)*θ.2)

theorem measurable_gaussianRecenter {Ω : Type*} [MeasurableSpace Ω]
    (v : ℝ≥0) {θ Z : Ω → ℝ × ℝ} (hθ : Measurable θ) (hZ : Measurable Z) :
    Measurable (fun ω => gaussianRecenter v (θ ω) (Z ω)) :=
  (hZ.fst.sub (hθ.fst.const_mul (v : ℝ))).prodMk (hZ.snd.sub (hθ.snd.const_mul (v : ℝ)))

private theorem gaussianPlanarTilt_eq_mul (v : ℝ≥0) (θ z : ℝ × ℝ) :
    gaussianPlanarTilt v θ z = gaussianScalarTilt v θ.1 z.1 * gaussianScalarTilt v θ.2 z.2 := by
  unfold gaussianPlanarTilt gaussianScalarTilt
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Tilting one isotropic planar Gaussian and subtracting the deterministic
tilt mean gives exactly the original independent planar Gaussian law. -/
theorem measurePreserving_gaussianRecenter_planarTilt (v : ℝ≥0) (θ : ℝ × ℝ) :
    MeasurePreserving (gaussianRecenter v θ)
      (((gaussianReal 0 v).prod (gaussianReal 0 v)).withDensity (gaussianPlanarTilt v θ))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  rw [show gaussianPlanarTilt v θ = fun z => gaussianScalarTilt v θ.1 z.1 *
    gaussianScalarTilt v θ.2 z.2 from funext (gaussianPlanarTilt_eq_mul v θ)]
  rw [← prod_withDensity (measurable_gaussianScalarTilt v θ.1) (measurable_gaussianScalarTilt v θ.2),
    gaussianReal_withDensity_scalarTilt, gaussianReal_withDensity_scalarTilt]
  have h₁ : MeasurePreserving (fun z : ℝ => z - (v : ℝ)*θ.1)
      (gaussianReal ((v : ℝ)*θ.1) v) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    simp [gaussianReal_map_sub_const]
  have h₂ : MeasurePreserving (fun z : ℝ => z - (v : ℝ)*θ.2)
      (gaussianReal ((v : ℝ)*θ.2) v) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    simp [gaussianReal_map_sub_const]
  exact h₁.prod h₂

end SineBetaMom

end
