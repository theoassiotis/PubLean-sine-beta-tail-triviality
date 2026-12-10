module

public import SineBetaMom.VerblunskyTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

private theorem beta_eq_integral_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a b = ∫ x : ℝ in 0..1, x^(a-1)*(1-x)^(b-1) := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2
    have hA : (a : ℂ) - 1 = ((a-1 : ℝ) : ℂ) := by push_cast; rfl
    have hB : (b : ℂ) - 1 = ((b-1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hA, hB, show (1 : ℂ) - (x : ℂ) = ((1-x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul]
    rfl
  · exact (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)).1

theorem two_mul_integral_sin_rpow {r : ℝ} (hr : 0 ≤ r) :
    2 * (∫ x : ℝ in 0..(Real.pi/2), |Real.sin x|^(2*r)) = beta (r+1/2) (1/2) := by
  let S (x : ℝ) := Real.sin x ^ (2 : ℕ)
  let g (x : ℝ) := x ^ (r-1/2) * (1-x) ^ (-(1/2 : ℝ))
  have hD (x : ℝ) : HasDerivAt S (2*Real.sin x*Real.cos x) x := by
    convert (Real.hasDerivAt_sin x).pow 2 using 1
    ring
  have hp : (0 : ℝ) < Real.pi/2 := by positivity [Real.pi_pos]
  have hs : Continuous S := by unfold S; fun_prop
  have hSin x (hx : x ∈ Ioo 0 (Real.pi/2)) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  have hCos x (hx : x ∈ Ioo 0 (Real.pi/2)) : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hI := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (a := 0) (b := Real.pi/2) hs.continuousOn (fun x _ => hD x) (fun x hx => by
      rw [min_eq_left hp.le, max_eq_right hp.le] at hx
      exact mul_nonneg (mul_nonneg two_pos.le (hSin x hx).le) (hCos x hx).le)
  rw [show S 0 = 0 by simp [S], show S (Real.pi/2) = 1 by simp [S]] at hI
  rw [beta_eq_integral_rpow (by positivity : 0 < r+1/2) (by norm_num : 0 < (1:ℝ)/2)]
  rw [show r+1/2-1 = r-1/2 by ring, show (1:ℝ)/2-1 = -(1/2) by ring, ← hI, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hp.le]
  intro x hx
  change 2*|Real.sin x|^(2*r) = _
  rw [abs_of_pos (hSin x hx)]
  change _ = ((Real.sin x)^2)^(r-1/2) *
    (1-(Real.sin x)^2)^(-(1/2 : ℝ)) * (2*Real.sin x*Real.cos x)
  rw [show 1-Real.sin x ^ 2 = Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
    ← Real.rpow_natCast_mul (hSin x hx).le, ← Real.rpow_natCast_mul (hCos x hx).le]
  push_cast
  have hS : 2*r = 2*(r-1/2)+1 := by ring
  have hC : (2:ℝ)*(-(1/2))+1 = 0 := by ring
  calc
    _ = 2*Real.sin x^(2*(r-1/2)+1)*Real.cos x^(2*(-(1/2 : ℝ))+1) := by rw [← hS, hC, Real.rpow_zero, mul_one]
    _ = _ := by
      rw [Real.rpow_add (hSin x hx), Real.rpow_add (hCos x hx), Real.rpow_one, Real.rpow_one]
      ring

/-- The terminal Haar coefficient supplies the first factor of the circular
Morris product. The identity is valid for every nonnegative real exponent. -/
theorem integral_uniformUnitPoint_norm_one_sub_rpow {r : ℝ} (hr : 0 ≤ r) :
    (∫ z, ‖(1:ℂ)-z‖^(2*r) ∂uniformUnitPoint) =
      Real.Gamma (1+2*r) / Real.Gamma (1+r)^2 := by
  let f (x : ℝ) := |Real.sin x|^(2*r)
  have hf : Continuous f := Real.continuous_sin.abs.rpow_const fun _ => Or.inr (by positivity)
  have hEven (x : ℝ) : f (-x) = f x := by simp [f, Real.sin_neg]
  have hM : Measurable (fun z : ℂ => ‖(1:ℂ)-z‖^(2*r)) := by fun_prop
  rw [uniformUnitPoint, integral_map continuous_unitPoint.measurable.aemeasurable hM.aestronglyMeasurable]
  rw [uniformAngle, integral_smul_measure]
  have hp : 0 < Real.pi := Real.pi_pos
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi by positivity),
    smul_eq_mul]
  have hChord (x : ℝ) : ‖(1:ℂ)-unitPoint x‖^(2*r) = (2:ℝ)^(2*r)*f ((1/2)*x) := by
    rw [norm_sub_rev, unitPoint, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg two_pos.le, Real.mul_rpow two_pos.le (abs_nonneg _)]
    rw [show x/2 = (1/2)*x by ring]
  simp_rw [hChord, integral_const_mul]
  rw [angleVolume, angleInterval, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_comp_mul_left f (by norm_num : (1:ℝ)/2 ≠ 0)]
  simp only [smul_eq_mul, show (1:ℝ)/2 * -Real.pi = -(Real.pi/2) by ring,
    show (1:ℝ)/2 * Real.pi = Real.pi/2 by ring]
  have hSplit : (∫ x : ℝ in -(Real.pi/2)..Real.pi/2, f x) =
      2 * (∫ x : ℝ in 0..Real.pi/2, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
      (hf.intervalIntegrable 0 _)]
    have hNeg := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi/2)
    simp only [hEven, neg_zero] at hNeg
    rw [← hNeg]
    ring
  rw [hSplit]
  have hBeta := two_mul_integral_sin_rpow hr
  change 2*(∫ x : ℝ in 0..Real.pi/2, f x) = _ at hBeta
  rw [hBeta]
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos (s := r+1/2) (by positivity)
  rw [show r+1/2+1/2 = r+1 by ring, show 2*(r+1/2) = 1+2*r by ring,
    show 1-(1+2*r) = -(2*r) by ring, Real.rpow_neg two_pos.le] at hdup
  rw [beta, Real.Gamma_one_half_eq, show r+1/2+1/2 = r+1 by ring, add_comm 1 r]
  have hG : 0 < Real.Gamma (r+1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < (2:ℝ)^(2*r) := Real.rpow_pos_of_pos two_pos _
  have hMul : (2:ℝ)^(2*r)*Real.Gamma (r+1/2)*Real.Gamma (r+1) =
      Real.Gamma (1+2*r)*Real.sqrt Real.pi := by
    rw [mul_assoc, hdup]
    field_simp [h2.ne']
  field_simp [hp.ne',hG.ne',h2.ne']
  rw [show (2*r+1)/2 = r+1/2 by ring]
  linear_combination Real.sqrt Real.pi * hMul + Real.Gamma (1+2*r) * Real.sq_sqrt hp.le

end SineBetaMom

end
