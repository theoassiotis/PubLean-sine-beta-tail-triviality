/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordIntegrability
public import CBetaE.CircularJackRotation

/-! # Every chord center: exact translation and uniform derivative variation -/

@[expose] public section

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace CBetaE

theorem unitPoint_coe_sub_mul (t s : ℝ) :
    unitPoint ((t - s : ℝ) : Angle) * unitPoint (s : Angle) = unitPoint (t : Angle) := by
  rw [← unitPoint_add, ← AddCircle.coe_add, sub_add_cancel]

theorem circleChordWeight_center_shift (delta s t : ℝ) :
    circleChordWeight delta (unitPoint (s : Angle)) t = circleChordWeight delta 1 (t - s) := by
  have hgap : unitPoint (t : Angle) - unitPoint (s : Angle) =
      (unitPoint ((t - s : ℝ) : Angle) - 1) * unitPoint (s : Angle) := by
    calc
      _ = unitPoint ((t - s : ℝ) : Angle) * unitPoint (s : Angle) - unitPoint (s : Angle) := by rw [unitPoint_coe_sub_mul]
      _ = _ := by ring
  simp only [circleChordWeight, hgap, norm_mul, norm_unitPoint, mul_one]

theorem circleChordDerivative_eq_zero_of_collision (delta : ℝ) (a : ℂ) (t : ℝ)
    (ha : unitPoint (t : Angle) = a) : circleChordDerivative delta a t = 0 := by
  simp only [circleChordDerivative, ha, sub_self, inner_zero_left, mul_zero, zero_mul]

theorem circleChordDerivative_center_shift (delta s t : ℝ) :
    circleChordDerivative delta (unitPoint (s : Angle)) t = circleChordDerivative delta 1 (t - s) := by
  have hmul := unitPoint_coe_sub_mul t s
  by_cases ha : unitPoint (t : Angle) = unitPoint (s : Angle)
  · have hne : unitPoint (s : Angle) ≠ 0 := norm_pos_iff.mp (by rw [norm_unitPoint]; norm_num)
    have hu : unitPoint ((t - s : ℝ) : Angle) = 1 := by
      apply mul_right_cancel₀ hne
      rw [one_mul, hmul, ha]
    rw [circleChordDerivative_eq_zero_of_collision delta _ t ha,
      circleChordDerivative_eq_zero_of_collision delta 1 (t - s) hu]
  · have hu : unitPoint ((t - s : ℝ) : Angle) ≠ 1 := by
      intro he
      rw [he, one_mul] at hmul
      exact ha hmul.symm
    have hfun : circleChordWeight delta (unitPoint (s : Angle)) =
        fun y : ℝ => circleChordWeight delta 1 (y - s) := funext (circleChordWeight_center_shift delta s)
    have he := (hasDerivAt_circleChordWeight_derivative delta 1 (t - s) hu).comp t
      ((hasDerivAt_id t).sub_const s)
    simp only [mul_one] at he
    change HasDerivAt (fun y : ℝ => circleChordWeight delta 1 (y - s)) (circleChordDerivative delta 1 (t - s)) t at he
    rw [← hfun] at he
    exact (hasDerivAt_circleChordWeight_derivative delta (unitPoint (s : Angle)) t ha).unique he

theorem intervalIntegrable_circleChordDerivative_center_coe {delta : ℝ} (hd : 0 < delta)
    (s a b : ℝ) : IntervalIntegrable (circleChordDerivative delta (unitPoint (s : Angle))) volume a b := by
  have hi := (intervalIntegrable_circleChordDerivative_one hd (a - s) (b - s)).comp_sub_right s
  have hfun : circleChordDerivative delta (unitPoint (s : Angle)) =
      fun x : ℝ => circleChordDerivative delta 1 (x - s) := funext (circleChordDerivative_center_shift delta s)
  rw [hfun]
  simpa only [sub_add_cancel] using hi

theorem integral_norm_circleChordDerivative_center_coe {delta : ℝ} (hd : 0 < delta)
    (s a : ℝ) :
    (∫ x in a..a + 1, ‖circleChordDerivative delta (unitPoint (s : Angle)) x‖) = 2 * 2 ^ (2 * delta) := by
  simp_rw [circleChordDerivative_center_shift]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => ‖circleChordDerivative delta 1 x‖) s]
  have he : a + 1 - s = (a - s) + 1 := by ring
  rw [he, integral_norm_circleChordDerivative_one_shift_period hd]

theorem intervalIntegrable_circleChordDerivative_center {delta : ℝ} (hd : 0 < delta)
    (s : Angle) (a b : ℝ) : IntervalIntegrable (circleChordDerivative delta (unitPoint s)) volume a b := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  exact intervalIntegrable_circleChordDerivative_center_coe hd s a b

theorem integral_norm_circleChordDerivative_center {delta : ℝ} (hd : 0 < delta)
    (s : Angle) (a : ℝ) :
    (∫ x in a..a + 1, ‖circleChordDerivative delta (unitPoint s) x‖) = 2 * 2 ^ (2 * delta) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  exact integral_norm_circleChordDerivative_center_coe hd s a

end CBetaE

end
