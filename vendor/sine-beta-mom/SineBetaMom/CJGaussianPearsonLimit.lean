module

public import SineBetaMom.CJGaussianPearson
public import SineBetaMom.RealGammaRatio
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SineBetaMom

/-- The density split into a normalized gamma ratio and a Pearson kernel. -/
theorem cjGaussianPearsonDensity_eq {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) (x : ℝ) :
    cjGaussianPearsonDensity δ s x =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.Gamma (s + (δ + 1)) / Real.Gamma (s + (δ + 1 / 2))) / s ^ (1 / 2 : ℝ)) *
        (1 + x ^ (2 : ℕ) / (2 * s)) ^ (-(s + δ + 1)) := by
  unfold cjGaussianPearsonDensity
  rw [cjPearsonDensity_gamma_ratio (by linarith)]
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]
  have hRoot : Real.sqrt (2 * s) * Real.sqrt Real.pi =
      Real.sqrt (2 * Real.pi) * s ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    ring
  have hGamma : s + δ + 1 - 1 / 2 = s + (δ + 1 / 2) := by ring
  rw [hGamma, show s + δ + 1 = s + (δ + 1) by ring]
  rw [← mul_assoc]
  congr 1
  have hg := (Real.Gamma_pos_of_pos (show 0 < s + (δ + 1 / 2) by linarith)).ne'
  have hS := (Real.sqrt_pos.2 (show 0 < 2 * s by positivity)).ne'
  have hPi := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2Pi := (Real.sqrt_pos.2 (show 0 < 2 * Real.pi by positivity)).ne'
  have hPow := (Real.rpow_pos_of_pos hs (1 / 2 : ℝ)).ne'
  field_simp [hg, hS, hPi, h2Pi, hPow]
  exact hRoot.symm

/-- The exact shape-dependent gamma normalizer tends to one. -/
theorem tendsto_cjGaussianPearson_gamma_ratio (δ : ℝ) :
    Tendsto (fun s : ℝ =>
      (Real.Gamma (s + (δ + 1)) / Real.Gamma (s + (δ + 1 / 2))) / s ^ (1 / 2 : ℝ))
      atTop (𝓝 1) := by
  simpa only [show (δ + 1) - (δ + 1 / 2) = (1 / 2 : ℝ) by ring] using
    tendsto_gamma_ratio_real (δ + 1) (δ + 1 / 2)

/-- The Pearson kernel has the correct Gaussian exponent at every real x. -/
theorem tendsto_cjGaussianPearson_kernel (δ x : ℝ) :
    Tendsto (fun s : ℝ => (1 + x ^ (2 : ℕ) / (2 * s)) ^ (-(s + δ + 1)))
      atTop (𝓝 (Real.exp (-(x ^ (2 : ℕ)) / 2))) := by
  have hLog := Real.tendsto_mul_log_one_add_div_atTop (x ^ (2 : ℕ) / 2)
  have hRatio : Tendsto (fun s : ℝ => 1 + (δ + 1) / s) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_div_atTop (δ + 1))
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp ((hLog.mul hRatio).neg)
  simp only [mul_one] at hExp
  rw [show -(x ^ (2 : ℕ) / 2) = -(x ^ (2 : ℕ)) / 2 by ring] at hExp
  apply hExp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + x ^ (2 : ℕ) / (2 * s))]
  change Real.exp (-(s * Real.log (1 + x ^ (2 : ℕ) / 2 / s) * (1 + (δ + 1) / s))) =
    Real.exp (Real.log (1 + x ^ (2 : ℕ) / (2 * s)) * (-(s + δ + 1)))
  apply congrArg Real.exp
  rw [show x ^ (2 : ℕ) / (2 * s) = (x ^ (2 : ℕ) / 2) / s by ring]
  field_simp
  ring

/-- Pointwise convergence to Mathlib's actual standard Gaussian density. -/
theorem tendsto_cjGaussianPearsonDensity {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    Tendsto (fun s : ℝ => cjGaussianPearsonDensity δ s x) atTop
      (𝓝 (gaussianPDFReal 0 1 x)) := by
  have h := ((tendsto_cjGaussianPearson_gamma_ratio δ).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).mul (tendsto_cjGaussianPearson_kernel δ x)
  have hTarget : (Real.sqrt (2 * Real.pi))⁻¹ * 1 * Real.exp (-(x ^ (2 : ℕ)) / 2) =
      gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal, div_eq_mul_inv]
  rw [hTarget] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (cjGaussianPearsonDensity_eq hδ hs x).symm

/-- ENNReal-valued density convergence, directly usable in common-part
couplings against the standard Gaussian probability measure. -/
theorem tendsto_cjGaussianPearsonDensity_ennreal {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    Tendsto (fun s : ℝ => ENNReal.ofReal (cjGaussianPearsonDensity δ s x)) atTop
      (𝓝 (gaussianPDF 0 1 x)) := by
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cjGaussianPearsonDensity hδ x)

end SineBetaMom

end
