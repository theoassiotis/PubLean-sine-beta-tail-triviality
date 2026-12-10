/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BetaKernelIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Real power moments and support of the literal beta probability measure -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace CBetaE

theorem ae_betaMeasure_mem_unit {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ∀ᵐ x ∂betaMeasure a b, x ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change (volume.withDensity (betaPDF a b)) ((Icc (0 : ℝ) 1)ᶜ) = 0
  rw [withDensity_apply (betaPDF a b) (measurableSet_Icc.compl)]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro x hx
  by_cases hx0 : x ≤ 0
  · exact betaPDF_eq_zero_of_nonpos hx0
  · exact betaPDF_eq_zero_of_one_le (by
      have hn : ¬ (0 ≤ x ∧ x ≤ 1) := hx
      have hp : 0 < x := lt_of_not_ge hx0
      by_contra hlt
      exact hn ⟨hp.le, le_of_lt (lt_of_not_ge hlt)⟩)

theorem lintegral_betaMeasure_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (∫⁻ x, ENNReal.ofReal (x ^ r) ∂betaMeasure a b) =
      ENNReal.ofReal (Real.Gamma (a + r) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma (a + b + r))) := by
  have hB : 0 < beta a b := beta_pos ha hb
  have har : 0 < a + r := add_pos_of_pos_of_nonneg ha hr
  have hfun : (fun x : ℝ => betaPDF a b x * ENNReal.ofReal (x ^ r)) =
      (Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 / beta a b) *
        ENNReal.ofReal (x ^ (a + r - 1) * (1 - x) ^ (b - 1))) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      rw [indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / beta a b)]
      congr 1
      have hp : x ^ (a - 1) * x ^ r = x ^ (a + r - 1) := by
        rw [← Real.rpow_add hx.1]
        congr 1
        ring
      calc
        _ = (1 / beta a b) * (x ^ (a - 1) * x ^ r) * (1 - x) ^ (b - 1) := by ring
        _ = _ := by rw [hp]; ring
    · rw [indicator_of_notMem hx]
      have hz : betaPDF a b x = 0 := by
        simp only [betaPDF, betaPDFReal, Set.mem_Ioo] at hx ⊢
        rw [ite_eq_right hx, ENNReal.ofReal_zero]
      rw [hz, zero_mul]
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul volume (by unfold betaPDF; fun_prop) (by fun_prop)]
  change (∫⁻ x : ℝ, betaPDF a b x * ENNReal.ofReal (x ^ r)) = _
  rw [hfun, lintegral_indicator measurableSet_Ioo,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_beta_kernel har hb, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / beta a b)]
  congr 1
  unfold beta
  have hga := (Real.Gamma_pos_of_pos ha).ne'
  have hgb := (Real.Gamma_pos_of_pos hb).ne'
  have hgab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hgarb := (Real.Gamma_pos_of_pos (add_pos har hb)).ne'
  rw [show a + r + b = a + b + r by ring]
  field_simp

theorem integrable_betaMeasure_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ => x ^ r) (betaMeasure a b) := by
  constructor
  · fun_prop
  · rw [hasFiniteIntegral_iff_ofReal ((ae_betaMeasure_mem_unit ha hb).mono
      (fun x hx => Real.rpow_nonneg hx.1 r)), lintegral_betaMeasure_rpow ha hb hr]
    exact ENNReal.ofReal_lt_top

theorem integral_betaMeasure_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (∫ x : ℝ, x ^ r ∂betaMeasure a b) =
      Real.Gamma (a + r) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma (a + b + r)) := by
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_betaMeasure_mem_unit ha hb).mono
    (fun x hx => Real.rpow_nonneg hx.1 r)) (by fun_prop),
    lintegral_betaMeasure_rpow ha hb hr, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha hr)).le
    (Real.Gamma_pos_of_pos (add_pos ha hb)).le)
      (mul_nonneg (Real.Gamma_pos_of_pos ha).le
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (add_pos ha hb) hr)).le)

end CBetaE

end
