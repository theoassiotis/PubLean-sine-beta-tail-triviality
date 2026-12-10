/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Nonnegative Beta integrals for the orbital-beta normalisation -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

/-- The unnormalised Beta kernel, with no integrability premise hidden in the
statement. Both endpoint singularities are covered by positive parameters. -/
theorem lintegral_beta_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x : ℝ in Ioo 0 1, ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  let B := ProbabilityTheory.beta a b
  have hB : 0 < B := ProbabilityTheory.beta_pos ha hb
  have hn := ProbabilityTheory.lintegral_betaPDF_eq_one ha hb
  rw [ProbabilityTheory.lintegral_betaPDF] at hn
  have hc : (∫⁻ x : ℝ in Ioo 0 1,
      ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) =
      ENNReal.ofReal B * (∫⁻ x : ℝ in Ioo 0 1,
        ENNReal.ofReal (1 / B * x ^ (a - 1) * (1 - x) ^ (b - 1))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x _
    change ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      ENNReal.ofReal B * ENNReal.ofReal (1 / B * x ^ (a - 1) * (1 - x) ^ (b - 1))
    rw [← ENNReal.ofReal_mul hB.le]
    congr 1
    field_simp [hB.ne']
  rw [hc, hn, mul_one]
  rfl

/-- Positive dilation of a nonnegative integral, with its Lebesgue Jacobian. -/
theorem lintegral_Ioo_dilate {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ in Ioo 0 L, f x) =
      ENNReal.ofReal L * ∫⁻ u : ℝ in Ioo 0 1, f (L * u) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioo (0 : ℝ) 1) (f := fun u : ℝ => L * u) (f' := fun _ => L) measurableSet_Ioo
    (fun u _ => by simpa only [mul_one, id_eq] using ((hasDerivAt_id u).const_mul L).hasDerivWithinAt)
    (fun _ _ _ _ he => mul_left_cancel₀ hL.ne' he) f
  rw [image_mul_left_Ioo hL, mul_zero, mul_one] at h
  simpa only [abs_of_pos hL, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using h

/-- The Beta convolution on an interval of arbitrary positive length. -/
theorem lintegral_beta_kernel_scaled {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) :
    (∫⁻ x : ℝ in Ioo 0 L, ENNReal.ofReal (x ^ (a - 1) * (L - x) ^ (b - 1))) =
      ENNReal.ofReal (L ^ (a + b - 1) *
        (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  rw [lintegral_Ioo_dilate hL]
  have hc : L * (L ^ (a - 1) * L ^ (b - 1)) = L ^ (a + b - 1) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (a - 1 + (b - 1)) := by rw [Real.rpow_one, Real.rpow_add hL]
      _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
  have he : (∫⁻ u : ℝ in Ioo 0 1,
      ENNReal.ofReal ((L * u) ^ (a - 1) * (L - L * u) ^ (b - 1))) =
      ENNReal.ofReal (L ^ (a - 1) * L ^ (b - 1)) *
        ∫⁻ u : ℝ in Ioo 0 1, ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change ENNReal.ofReal ((L * u) ^ (a - 1) * (L - L * u) ^ (b - 1)) =
      ENNReal.ofReal (L ^ (a - 1) * L ^ (b - 1)) *
        ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1))
    rw [show L - L * u = L * (1 - u) by ring,
      Real.mul_rpow hL.le hu.1.le, Real.mul_rpow hL.le (by linarith [hu.2]),
      ← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hL _)).le]
    congr 1
    ring
  rw [he, lintegral_beta_kernel ha hb, ← mul_assoc,
    ← ENNReal.ofReal_mul hL.le, hc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hL _).le]

/-- Translation to an interval starting at zero introduces no Jacobian factor. -/
theorem lintegral_Ioo_translate (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ in Ioo a b, f x) = ∫⁻ t : ℝ in Ioo 0 (b - a), f (a + t) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioo (0 : ℝ) (b - a)) (f := fun t : ℝ => a + t) (f' := fun _ => 1) measurableSet_Ioo
    (fun t _ => by simpa only [id_eq] using ((hasDerivAt_id t).const_add a).hasDerivWithinAt)
    (fun _ _ _ _ he => add_left_cancel he) f
  simpa only [image_const_add_Ioo, add_zero, add_sub_cancel, abs_one,
    ENNReal.ofReal_one, one_mul] using h

end CBetaE

end
