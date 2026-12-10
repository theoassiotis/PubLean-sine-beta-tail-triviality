module

public import SineBetaMom.CJGaussianPearson
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SineBetaMom

/-- The nonnegative variance `(2g)⁻¹` corresponding to a gamma clock variable. -/
noncomputable def hyperbolicInverseGammaVariance (g : ℝ) : ℝ≥0 := ((2*g)⁻¹).toNNReal

theorem measurable_hyperbolicInverseGammaVariance : Measurable hyperbolicInverseGammaVariance :=
  continuous_real_toNNReal.measurable.comp ((measurable_id.const_mul (2:ℝ)).inv)

private theorem gaussianPDFReal_inverseGammaVariance {g : ℝ} (hg : 0 < g) (x : ℝ) :
    gaussianPDFReal 0 (hyperbolicInverseGammaVariance g) x =
      g ^ (1/2:ℝ) / Real.sqrt Real.pi * Real.exp (-(g*x^2)) := by
  have hg0 : (2*g:ℝ) ≠ 0 := mul_ne_zero (by norm_num) hg.ne'
  have hv : (hyperbolicInverseGammaVariance g : ℝ) = (2*g)⁻¹ :=
    Real.coe_toNNReal _ (by positivity)
  have hNorm : 2*Real.pi*(2*g)⁻¹ = Real.pi/g := by field_simp
  have hArg : -x^2/(2*(2*g)⁻¹) = -(g*x^2) := by
    field_simp
  rw [gaussianPDFReal, sub_zero, hv, hNorm, hArg, Real.sqrt_div Real.pi_pos.le, inv_div,
    Real.sqrt_eq_rpow g]

private theorem gammaPDFReal_mul_gaussianPDFReal_inverseGamma {c g : ℝ}
    (hc : 0 < c) (hg : 0 < g) (x : ℝ) :
    gammaPDFReal c 1 g * gaussianPDFReal 0 (hyperbolicInverseGammaVariance g) x =
      cjPearsonDensity (c+1/2) x * gammaPDFReal (c+1/2) (1+x^2) g := by
  let m := c+1/2
  let a := 1+x^2
  have hm : 1/2 < m := by dsimp [m]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hGamma : 0 < Real.Gamma m := Real.Gamma_pos_of_pos (by linarith)
  have hPow : g^(c-1) * g^(1/2:ℝ) = g^(m-1) := by
    rw [← Real.rpow_add hg]
    congr 1
    dsimp [m]
    ring
  have hExp : Real.exp (-g) * Real.exp (-(g*x^2)) = Real.exp (-(a*g)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hCancel : a^(-m)*a^m = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  change gammaPDFReal c 1 g * gaussianPDFReal 0 (hyperbolicInverseGammaVariance g) x =
    cjPearsonDensity m x * gammaPDFReal m a g
  rw [gaussianPDFReal_inverseGammaVariance hg, cjPearsonDensity_gamma_ratio hm,
    show m-1/2=c by dsimp [m]; ring]
  simp only [gammaPDFReal, ite_eq_left hg.le, Real.one_rpow, one_mul]
  change (1 / Real.Gamma c * g^(c-1) * Real.exp (-g)) *
      (g^(1/2:ℝ) / Real.sqrt Real.pi * Real.exp (-(g*x^2))) =
    (Real.Gamma m / (Real.sqrt Real.pi * Real.Gamma c) * a^(-m)) *
      (a^m / Real.Gamma m * g^(m-1) * Real.exp (-(a*g)))
  calc
    _ = (1 / Real.Gamma c / Real.sqrt Real.pi) * (g^(c-1)*g^(1/2:ℝ)) *
        (Real.exp (-g) * Real.exp (-(g*x^2))) := by ring
    _ = (1 / Real.Gamma c / Real.sqrt Real.pi) * g^(m-1) * Real.exp (-(a*g)) := by rw [hPow,hExp]
    _ = _ := by
      rw [show (Real.Gamma m / (Real.sqrt Real.pi * Real.Gamma c) * a^(-m)) *
          (a^m / Real.Gamma m * g^(m-1) * Real.exp (-(a*g))) =
        (Real.Gamma m / (Real.sqrt Real.pi * Real.Gamma c) / Real.Gamma m) *
          (a^(-m)*a^m) * g^(m-1) * Real.exp (-(a*g)) by ring, hCancel, mul_one]
      field_simp [hGamma.ne', (Real.Gamma_pos_of_pos hc).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']

/-- Integrating the conditional centered Gaussian density over the unit-rate
gamma variable gives the exact zero-skew Pearson density. -/
theorem lintegral_gaussianPDF_inverseGamma_eq_cjPearsonDensity {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫⁻ g, gaussianPDF 0 (hyperbolicInverseGammaVariance g) x ∂gammaMeasure c 1) =
      ENNReal.ofReal (cjPearsonDensity (c+1/2) x) := by
  have hG : Measurable (fun g : ℝ => gaussianPDF 0 (hyperbolicInverseGammaVariance g) x) :=
    measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
      (measurable_hyperbolicInverseGammaVariance.prodMk measurable_const))
  have hGamma : Measurable (gammaPDF c 1) := (measurable_gammaPDFReal c 1).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hGamma hG]
  let m := c+1/2
  let a := 1+x^2
  have hm : 0 < m := by dsimp [m]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 ≤ cjPearsonDensity m x := by
    rw [cjPearsonDensity_gamma_ratio (show 1/2 < m by dsimp [m]; linarith)]
    have h : 0 < m-1/2 := by dsimp [m]; linarith
    positivity
  calc
    _ = ∫⁻ g, ENNReal.ofReal (cjPearsonDensity m x) * gammaPDF m a g := by
      apply lintegral_congr_ae
      have hne : ∀ᵐ g ∂(volume:Measure ℝ), g ≠ 0 := by simp [ae_iff]
      filter_upwards [hne] with g hg
      rcases lt_or_gt_of_ne hg with h | h
      · simp [Pi.mul_apply, gammaPDF_of_neg h]
      · simp only [Pi.mul_apply, gammaPDF, gaussianPDF]
        rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hc zero_lt_one _),
          ← ENNReal.ofReal_mul hD, gammaPDFReal_mul_gaussianPDFReal_inverseGamma hc h]
    _ = _ := by
      have hGamma' : Measurable (gammaPDF m a) := (measurable_gammaPDFReal m a).ennreal_ofReal
      rw [lintegral_const_mul _ hGamma', lintegral_gammaPDF_eq_one hm ha, mul_one]

end SineBetaMom

end
