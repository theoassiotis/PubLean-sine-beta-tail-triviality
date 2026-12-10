module

public import SineBetaMom.CJGaussianBetaPrimeDensity
public import SineBetaMom.RealGammaRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaMom

private theorem cjGaussianBetaPrimeDensity_zero_eq_gammaRatios {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ) :
    let c := 2 * δ + 1
    cjGaussianBetaPrimeDensity s δ 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.Gamma (s + c/2) / Real.Gamma (s + 0)) / s ^ (c/2 - 0)) *
        ((Real.Gamma (s + (c+1)/2) / Real.Gamma (s + c)) / s ^ ((c+1)/2 - c)) := by
  intro c
  have hc : 0 < c := by dsimp only [c]; positivity
  have hD := Real.Gamma_mul_Gamma_add_half_of_pos (s := s+c/2) (by positivity)
  rw [show s+c/2+1/2 = s+(c+1)/2 by ring, show 2*(s+c/2) = s+(s+c) by ring,
    show 1-(s+(s+c)) = 1+(-(s+(s+c))) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hD
  have hG :
      Real.Gamma (s+(s+c)) * (2:ℝ)^(-(s+(s+c))) =
        Real.Gamma (s+c/2) * Real.Gamma (s+(c+1)/2) / (2 * Real.sqrt Real.pi) := by
    apply (eq_div_iff (by positivity : 2 * Real.sqrt Real.pi ≠ 0)).2
    rw [hD]
    ring
  have hPow : s ^ (c/2 - 0) * s ^ ((c+1)/2 - c) = Real.sqrt s := by
    rw [← Real.rpow_add hs, show c/2-0+((c+1)/2-c) = 1/2 by ring, Real.sqrt_eq_rpow]
  have hSqrt : Real.sqrt s = Real.sqrt (s/2) * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ s/2)]
    congr 1
    ring
  have hDen : Real.sqrt (2*Real.pi) * Real.sqrt s = 2 * Real.sqrt (s/2) * Real.sqrt Real.pi := by
    rw [hSqrt, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = (Real.sqrt 2)^2 * Real.sqrt (s/2) * Real.sqrt Real.pi := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hV : cjGaussianBetaPrimeDensity s δ 0 =
      (Real.Gamma (s+(s+c)) * (2:ℝ)^(-(s+(s+c)))) /
        (Real.sqrt (s/2) * (Real.Gamma s * Real.Gamma (s+c))) := by
    dsimp only [cjGaussianBetaPrimeDensity, cjBetaPrimeDensity, c]
    simp only [zero_div, add_zero, zero_lt_one, ite_true, Real.one_rpow, mul_one, (show (1:ℝ)+1=2 by norm_num)]
    ring
  rw [hV, hG, add_zero]
  calc
    _ = Real.Gamma (s+c/2) * Real.Gamma (s+(c+1)/2) /
        ((2 * Real.sqrt (s/2) * Real.sqrt Real.pi) * (Real.Gamma s * Real.Gamma (s+c))) := by
      ring
    _ = _ := by
      rw [← hDen, ← hPow]
      ring

/-- The density at its centering point has the standard Gaussian normalizing
limit, including the reciprocal affine Jacobian. -/
theorem tendsto_cjGaussianBetaPrimeDensity_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => cjGaussianBetaPrimeDensity s δ 0) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
  let c := 2 * δ + 1
  have h1 := tendsto_gamma_ratio_real (c / 2) 0
  have h2 := tendsto_gamma_ratio_real ((c+1)/2) c
  have hT := (h1.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).mul h2
  rw [mul_one, mul_one] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact (cjGaussianBetaPrimeDensity_zero_eq_gammaRatios hs hδ).symm

end SineBetaMom

end
