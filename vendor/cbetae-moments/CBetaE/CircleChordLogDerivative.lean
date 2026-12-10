/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordTorusDerivatives

/-! # Complex logarithmic derivatives of circle chord powers -/

@[expose] public section

open scoped Classical RealInnerProductSpace

namespace CBetaE

theorem circleChord_norm_square_derivative_mul_gap (s t : Angle) :
    ((2 * ⟪unitPoint t - unitPoint s,
      (2 * (Real.pi : ℂ) * Complex.I) * unitPoint t⟫ : ℝ) : ℂ) * (unitPoint t - unitPoint s) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((‖unitPoint t - unitPoint s‖ ^ 2 : ℝ) : ℂ) *
        (unitPoint t + unitPoint s) := by
  have hz : starRingEnd ℂ (unitPoint t) * unitPoint t = 1 := by
    simpa only [norm_unitPoint, one_pow, Complex.ofReal_one] using Complex.conj_mul' (unitPoint t)
  have ha : starRingEnd ℂ (unitPoint s) * unitPoint s = 1 := by
    simpa only [norm_unitPoint, one_pow, Complex.ofReal_one] using Complex.conj_mul' (unitPoint s)
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  change ((2 * Complex.re (starRingEnd ℂ (unitPoint t - unitPoint s) *
    ((2 * (Real.pi : ℂ) * Complex.I) * unitPoint t)) : ℝ) : ℂ) *
      (unitPoint t - unitPoint s) = _
  rw [← Complex.add_conj, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
  linear_combination -(2 * (Real.pi : ℂ) * Complex.I) * (unitPoint t - unitPoint s) * (hz - ha)

theorem circleChordTorusDerivative_mul_gap {delta : ℝ} (hd : 0 < delta) (s t : Angle) :
    (circleChordTorusDerivative delta s t : ℂ) * (unitPoint t - unitPoint s) =
      (2 * (Real.pi : ℂ) * Complex.I) * delta *
        (‖unitPoint t - unitPoint s‖ ^ (2 * delta) : ℝ) * (unitPoint t + unitPoint s) := by
  by_cases he : unitPoint t = unitPoint s
  · simp only [circleChordTorusDerivative, he, sub_self, inner_zero_left, zero_mul,
      Complex.ofReal_zero, norm_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0), mul_zero]
  · have hq : ‖unitPoint t - unitPoint s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
    have hqc : ((‖unitPoint t - unitPoint s‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    have hr : ‖unitPoint t - unitPoint s‖ ^ (2 * delta) = (‖unitPoint t - unitPoint s‖ ^ 2) ^ delta :=
      Real.rpow_natCast_mul (norm_nonneg _) 2 delta
    rw [hr]
    unfold circleChordTorusDerivative
    rw [Real.rpow_sub_one hq]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    calc
      _ = (((2 * ⟪unitPoint t - unitPoint s,
          (2 * (Real.pi : ℂ) * Complex.I) * unitPoint t⟫ : ℝ) : ℂ) *
          (unitPoint t - unitPoint s)) * delta *
          (((‖unitPoint t - unitPoint s‖ ^ 2) ^ delta : ℝ) : ℂ) /
          ((‖unitPoint t - unitPoint s‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by
        rw [circleChord_norm_square_derivative_mul_gap]
        field_simp [hqc]

end CBetaE

end
