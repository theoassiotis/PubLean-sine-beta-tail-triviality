/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensityVandermonde
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Sine geometry and half-period derivative signs of the actual chord weight -/

@[expose] public section

open Set
open scoped Classical RealInnerProductSpace

namespace CBetaE

noncomputable def circleChordDerivative (delta : ℝ) (a : ℂ) (t : ℝ) : ℝ :=
  (2 * ⟪unitPoint (t : Angle) - a, (2 * (Real.pi : ℂ) * Complex.I) * unitPoint (t : Angle)⟫) *
    delta * (‖unitPoint (t : Angle) - a‖ ^ 2) ^ (delta - 1)

theorem hasDerivAt_circleChordWeight_derivative (delta : ℝ) (a : ℂ) (t : ℝ)
    (ha : unitPoint (t : Angle) ≠ a) :
    HasDerivAt (circleChordWeight delta a) (circleChordDerivative delta a t) t :=
  hasDerivAt_circleChordWeight delta a t ha

theorem unitPoint_coe_periodic : Function.Periodic (fun t : ℝ => unitPoint (t : Angle)) 1 := by
  intro t
  change unitPoint ((t + 1 : ℝ) : Angle) = unitPoint (t : Angle)
  rw [AddCircle.coe_add_period]

theorem circleChordWeight_periodic (delta : ℝ) (a : ℂ) :
    Function.Periodic (circleChordWeight delta a) 1 := by
  intro t
  unfold circleChordWeight
  have he : unitPoint ((t + 1 : ℝ) : Angle) = unitPoint (t : Angle) := unitPoint_coe_periodic t
  rw [he]

theorem circleChordDerivative_periodic (delta : ℝ) (a : ℂ) :
    Function.Periodic (circleChordDerivative delta a) 1 := by
  intro t
  unfold circleChordDerivative
  have he : unitPoint ((t + 1 : ℝ) : Angle) = unitPoint (t : Angle) := unitPoint_coe_periodic t
  rw [he]

theorem norm_unitPoint_coe_sub_one (t : ℝ) :
    ‖unitPoint (t : Angle) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have he : unitPoint (t : Angle) = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [unitPoint, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have ht : (2 * Real.pi * t) / 2 = Real.pi * t := by ring
  simp only [ht, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem circleChordWeight_eq_sine_on_unit (delta t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    circleChordWeight delta 1 t = (2 * Real.sin (Real.pi * t)) ^ (2 * delta) := by
  have hs : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le ht.1, by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le⟩
  rw [circleChordWeight, norm_unitPoint_coe_sub_one, abs_of_nonneg hs]

theorem sin_pi_mul_pos_of_unit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
  simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos

theorem unitPoint_ne_one_on_unit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : unitPoint (t : Angle) ≠ 1 := by
  have hs : 0 < Real.sin (Real.pi * t) :=
    sin_pi_mul_pos_of_unit ht
  have hn : 0 < ‖unitPoint (t : Angle) - 1‖ := by rw [norm_unitPoint_coe_sub_one]; positivity
  exact sub_ne_zero.mp (norm_pos_iff.mp hn)

theorem hasDerivAt_circleChordWeight_sine (delta : ℝ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (circleChordWeight delta 1)
      ((2 * (Real.cos (Real.pi * t) * Real.pi)) * (2 * delta) *
        (2 * Real.sin (Real.pi * t)) ^ (2 * delta - 1)) t := by
  have hs : 0 < Real.sin (Real.pi * t) :=
    sin_pi_mul_pos_of_unit ht
  have hf := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul Real.pi)).const_mul 2
  have he := hf.rpow_const (p := 2 * delta) (Or.inl (by positivity : 2 * Real.sin (Real.pi * t) ≠ 0))
  simp only [Function.comp_apply, mul_one] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.eventually_mem ht] with x hx
  exact circleChordWeight_eq_sine_on_unit delta x ⟨hx.1.le, hx.2.le⟩

theorem circleChordDerivative_eq_sine (delta t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    circleChordDerivative delta 1 t =
      (2 * (Real.cos (Real.pi * t) * Real.pi)) * (2 * delta) *
        (2 * Real.sin (Real.pi * t)) ^ (2 * delta - 1) :=
  (hasDerivAt_circleChordWeight_derivative delta 1 t (unitPoint_ne_one_on_unit ht)).unique
    (hasDerivAt_circleChordWeight_sine delta t ht)

theorem circleChordDerivative_nonneg_first_half {delta : ℝ} (hd : 0 < delta)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 0 ≤ circleChordDerivative delta 1 t := by
  have hu : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [circleChordDerivative_eq_sine delta t hu]
  have hs : 0 < Real.sin (Real.pi * t) :=
    sin_pi_mul_pos_of_unit hu
  have hc : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, mul_pos Real.pi_pos ht.1], by
      nlinarith [mul_lt_mul_of_pos_left ht.2 Real.pi_pos]⟩
  positivity

theorem circleChordDerivative_nonpos_second_half {delta : ℝ} (hd : 0 < delta)
    (t : ℝ) (ht : t ∈ Ioo (1 / 2 : ℝ) 1) : circleChordDerivative delta 1 t ≤ 0 := by
  have hu : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [circleChordDerivative_eq_sine delta t hu]
  have hs : 0 < Real.sin (Real.pi * t) :=
    sin_pi_mul_pos_of_unit hu
  have hc : Real.cos (Real.pi * t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [mul_lt_mul_of_pos_left ht.1 Real.pi_pos])
      (by nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left ht.2 Real.pi_pos])
  calc
    _ = Real.cos (Real.pi * t) *
        (2 * Real.pi * (2 * delta) * (2 * Real.sin (Real.pi * t)) ^ (2 * delta - 1)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)

end CBetaE

end
