module

public import SineBetaMom.Verblunsky
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem integral_beta_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (u-1) * (1-x) ^ (v-1)) = beta u v := by
  have h : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ↑(∫ x in Ioo (0 : ℝ) 1, x ^ (u-1) * (1-x) ^ (v-1)) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  rw [beta_eq_betaIntegralReal u v hu hv, h, Complex.ofReal_re]

private theorem integral_pow_beta_one {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x, x^k ∂betaMeasure 1 a) = beta ((k : ℝ)+1) a / beta 1 a := by
  have hm : Measurable (betaPDF 1 a) := (measurable_betaPDFReal 1 a).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => x^k)]
  have heq : (fun x : ℝ => (betaPDF 1 a x).toReal • x^k) =
      (Ioo (0 : ℝ) 1).indicator (fun x => (1 / beta 1 a) * (x^(k : ℕ) * (1-x)^(a-1))) := by
    funext x
    rw [indicator_apply]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hB : 0 < beta 1 a := beta_pos one_pos ha
      have hx' : 0 < x ∧ x < 1 := hx
      have hpow : 0 ≤ (1-x)^(a-1) := Real.rpow_nonneg (sub_nonneg.mpr hx'.2.le) _
      rw [ite_eq_left hx, betaPDF, betaPDFReal, ite_eq_left hx', sub_self,
        Real.rpow_zero, mul_one, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hpow), smul_eq_mul]
      ring
    · simp [hx, betaPDF, betaPDFReal, show ¬(0 < x ∧ x < 1) from hx]
  rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul]
  have h : (∫ x in Ioo (0 : ℝ) 1, x ^ k * (1-x)^(a-1)) = beta ((k : ℝ)+1) a := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      integral_beta_rpow (u := (k : ℝ)+1) (v := a) (by positivity) ha
  rw [h, div_mul_eq_mul_div, one_mul]

private theorem integral_norm_pow_beta_one {β : ℝ} (hβ : 0 < β) (j k : ℕ) :
    (∫ z, ‖z‖ ^ (2*k) ∂verblunskyLaw β j) =
      beta ((k : ℝ)+1) (β * ((j : ℝ)+1) / 2) / beta 1 (β * ((j : ℝ)+1) / 2) := by
  let a := β * ((j : ℝ)+1) / 2
  have hLaw := (verblunskyLaw_hasLaw_norm_sq β j).map_eq
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := (continuous_norm.pow 2).measurable
  have hk : Measurable (fun x : ℝ => x^k) := (continuous_id.pow _).measurable
  change _ = beta ((k : ℝ)+1) a / beta 1 a
  calc
    _ = ∫ z, (‖z‖^2)^k ∂verblunskyLaw β j := by simp only [pow_mul]
    _ = ∫ x, x^k ∂(verblunskyLaw β j).map (fun z : ℂ => ‖z‖^2) :=
      (integral_map hm.aemeasurable hk.aestronglyMeasurable).symm
    _ = _ := by rw [hLaw]; exact integral_pow_beta_one (by positivity) k

/-- Radial second moment of the isotropic coefficient in §3.2. -/
theorem integral_verblunsky_norm_sq (β : ℝ) (hβ : 0 < β) (j : ℕ) :
    (∫ z, ‖z‖ ^ (2 : ℕ) ∂verblunskyLaw β j) = (1 + β*((j : ℝ)+1)/2)⁻¹ := by
  have h := integral_norm_pow_beta_one hβ j 1
  let a := β * ((j : ℝ)+1) / 2
  have ha : 0 < a := by positivity
  change _ = (1+a)⁻¹
  rw [show (∫ z, ‖z‖^2 ∂verblunskyLaw β j) = beta 2 a / beta 1 a by norm_num [a] at h ⊢; exact h]
  have hGa : 0 < Real.Gamma (1+a) := Real.Gamma_pos_of_pos (by positivity)
  rw [beta, beta, Real.Gamma_two, Real.Gamma_one,
    show 2+a = (1+a)+1 by ring, Real.Gamma_add_one (by positivity : 0 < 1+a).ne']
  field_simp [ha.ne', hGa.ne', (Real.Gamma_pos_of_pos ha).ne', (show 1+a ≠ 0 by positivity)]

/-- The fourth radial moment needed to control terms of degree at least four. -/
theorem integral_verblunsky_norm_four (β : ℝ) (hβ : 0 < β) (j : ℕ) :
    (∫ z, ‖z‖ ^ (4 : ℕ) ∂verblunskyLaw β j) =
      2 / ((1 + β*((j : ℝ)+1)/2) * (2 + β*((j : ℝ)+1)/2)) := by
  have h := integral_norm_pow_beta_one hβ j 2
  let a := β * ((j : ℝ)+1) / 2
  have ha : 0 < a := by positivity
  change _ = 2 / ((1+a)*(2+a))
  rw [show (∫ z, ‖z‖^4 ∂verblunskyLaw β j) = beta 3 a / beta 1 a by norm_num [a] at h ⊢; exact h]
  have hGa : 0 < Real.Gamma (1+a) := Real.Gamma_pos_of_pos (by positivity)
  rw [beta, beta, show Real.Gamma 3 = 2 by norm_num [show (3 : ℝ) = 2+1 by norm_num,
      Real.Gamma_add_one, Real.Gamma_two], Real.Gamma_one,
    show 3+a = (2+a)+1 by ring, Real.Gamma_add_one (by positivity : 0 < 2+a).ne',
    show 2+a = (1+a)+1 by ring, Real.Gamma_add_one (by positivity : 0 < 1+a).ne']
  field_simp [ha.ne', hGa.ne', (Real.Gamma_pos_of_pos ha).ne',
    (show 1+a ≠ 0 by positivity), (show 2+a ≠ 0 by positivity)]

end SineBetaMom

end
