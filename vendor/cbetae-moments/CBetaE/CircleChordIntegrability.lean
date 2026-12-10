/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Chord derivative integrability and exact one-period variation for all positive parameters -/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace CBetaE

theorem intervalIntegrable_circleChordDerivative_first_half {delta : ℝ} (hd : 0 < delta) :
    IntervalIntegrable (circleChordDerivative delta 1) volume 0 (1 / 2) := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    ((continuous_circleChordWeight hd 1).continuousOn)
  · intro x hx
    have hu : x ∈ Ioo (0 : ℝ) 1 := by
      simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      exact ⟨hx.1, by linarith [hx.2]⟩
    exact hasDerivAt_circleChordWeight_derivative delta 1 x (unitPoint_ne_one_on_unit hu)
  · intro x hx
    apply circleChordDerivative_nonneg_first_half hd x
    simpa only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hx

theorem intervalIntegrable_circleChordDerivative_second_half {delta : ℝ} (hd : 0 < delta) :
    IntervalIntegrable (circleChordDerivative delta 1) volume (1 / 2) 1 := by
  have hi : IntervalIntegrable (fun x => -circleChordDerivative delta 1 x) volume (1 / 2) 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      ((continuous_circleChordWeight hd 1).neg.continuousOn)
    · intro x hx
      have hu : x ∈ Ioo (0 : ℝ) 1 := by
        simp only [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        exact ⟨by linarith [hx.1], hx.2⟩
      exact (hasDerivAt_circleChordWeight_derivative delta 1 x (unitPoint_ne_one_on_unit hu)).neg
    · intro x hx
      have hu : x ∈ Ioo (1 / 2 : ℝ) 1 := by
        simpa only [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] using hx
      exact neg_nonneg.mpr (circleChordDerivative_nonpos_second_half hd x hu)
  convert hi.neg using 1
  funext x
  simp only [Pi.neg_apply, neg_neg]

theorem intervalIntegrable_circleChordDerivative_one_period {delta : ℝ} (hd : 0 < delta) :
    IntervalIntegrable (circleChordDerivative delta 1) volume 0 1 :=
  (intervalIntegrable_circleChordDerivative_first_half hd).trans (intervalIntegrable_circleChordDerivative_second_half hd)

theorem intervalIntegrable_circleChordDerivative_one {delta : ℝ} (hd : 0 < delta) (a b : ℝ) :
    IntervalIntegrable (circleChordDerivative delta 1) volume a b :=
  (circleChordDerivative_periodic delta 1).intervalIntegrable₀ one_ne_zero
    (intervalIntegrable_circleChordDerivative_one_period hd) a b

theorem circleChordWeight_one_zero {delta : ℝ} (hd : 0 < delta) : circleChordWeight delta 1 0 = 0 := by
  rw [circleChordWeight_eq_sine_on_unit delta 0 (by constructor <;> norm_num)]
  simp only [mul_zero, Real.sin_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0)]

theorem circleChordWeight_one_half (delta : ℝ) : circleChordWeight delta 1 (1 / 2) = 2 ^ (2 * delta) := by
  rw [circleChordWeight_eq_sine_on_unit delta (1 / 2) (by constructor <;> norm_num)]
  have he : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [he, Real.sin_pi_div_two, mul_one]

theorem circleChordWeight_one_one {delta : ℝ} (hd : 0 < delta) : circleChordWeight delta 1 1 = 0 := by
  rw [circleChordWeight_eq_sine_on_unit delta 1 (by constructor <;> norm_num)]
  simp only [mul_one, Real.sin_pi, mul_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0)]

theorem integral_circleChordDerivative_first_half {delta : ℝ} (hd : 0 < delta) :
    (∫ x in (0 : ℝ)..(1 / 2), circleChordDerivative delta 1 x) = 2 ^ (2 * delta) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((continuous_circleChordWeight hd 1).continuousOn)
    (fun x hx => hasDerivAt_circleChordWeight_derivative delta 1 x
      (unitPoint_ne_one_on_unit ⟨hx.1, by linarith [hx.2]⟩))
    (intervalIntegrable_circleChordDerivative_first_half hd)
  rw [circleChordWeight_one_half, circleChordWeight_one_zero hd, sub_zero] at he
  exact he

theorem integral_circleChordDerivative_second_half {delta : ℝ} (hd : 0 < delta) :
    (∫ x in (1 / 2 : ℝ)..1, circleChordDerivative delta 1 x) = -(2 ^ (2 * delta)) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    ((continuous_circleChordWeight hd 1).continuousOn)
    (fun x hx => hasDerivAt_circleChordWeight_derivative delta 1 x
      (unitPoint_ne_one_on_unit ⟨by linarith [hx.1], hx.2⟩))
    (intervalIntegrable_circleChordDerivative_second_half hd)
  rw [circleChordWeight_one_one hd, circleChordWeight_one_half, zero_sub] at he
  exact he

/-- Exact L1 variation, including the singular derivative range 0<delta<1/2. -/
theorem integral_norm_circleChordDerivative_one_period {delta : ℝ} (hd : 0 < delta) :
    (∫ x in (0 : ℝ)..1, ‖circleChordDerivative delta 1 x‖) = 2 * 2 ^ (2 * delta) := by
  have hi₁ := intervalIntegrable_circleChordDerivative_first_half hd
  have hi₂ := intervalIntegrable_circleChordDerivative_second_half hd
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁.norm hi₂.norm]
  have hL : (∫ x in (0 : ℝ)..(1 / 2), ‖circleChordDerivative delta 1 x‖) = 2 ^ (2 * delta) := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / 2), circleChordDerivative delta 1 x := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        change ‖circleChordDerivative delta 1 x‖ = circleChordDerivative delta 1 x
        rw [Real.norm_eq_abs, abs_of_nonneg (circleChordDerivative_nonneg_first_half hd x hx)]
      _ = _ := integral_circleChordDerivative_first_half hd
  have hR : (∫ x in (1 / 2 : ℝ)..1, ‖circleChordDerivative delta 1 x‖) = 2 ^ (2 * delta) := by
    calc
      _ = ∫ x in (1 / 2 : ℝ)..1, -circleChordDerivative delta 1 x := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        change ‖circleChordDerivative delta 1 x‖ = -circleChordDerivative delta 1 x
        rw [Real.norm_eq_abs, abs_of_nonpos (circleChordDerivative_nonpos_second_half hd x hx)]
      _ = _ := by rw [intervalIntegral.integral_neg, integral_circleChordDerivative_second_half hd, neg_neg]
  rw [hL, hR]
  ring

theorem integral_norm_circleChordDerivative_one_shift_period {delta : ℝ} (hd : 0 < delta) (a : ℝ) :
    (∫ x in a..a + 1, ‖circleChordDerivative delta 1 x‖) = 2 * 2 ^ (2 * delta) := by
  have hp : Function.Periodic (fun x => ‖circleChordDerivative delta 1 x‖) 1 := by
    intro x
    change ‖circleChordDerivative delta 1 (x + 1)‖ = ‖circleChordDerivative delta 1 x‖
    rw [circleChordDerivative_periodic delta 1 x]
  rw [hp.intervalIntegral_add_eq a 0, zero_add, integral_norm_circleChordDerivative_one_period hd]

end CBetaE

end
