/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CharacteristicPolynomialPhases

/-! # The exact Matsumoto input, proved for the original source definitions

Finite dual Cauchy and normalized circular projection give the average.
The repeated variables, determinant phase, reciprocal parameter and signs
are then identified with the existing mixedMoment and jackMomentIntegrand.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem mixedMoment_phase_identity (N k q : ℕ) {delta : ℝ} (hd : 0 < delta)
    (t : Fin k → Angle) :
    (∏ j, unitPoint (t j) ^ (N * q)) * (mixedMoment (N := N) q (2 * delta) (by positivity) t : ℂ) =
      jackEvaluation delta⁻¹ (inv_pos.mpr hd) (rectangularSignature N (k * q)) (repeatedPoints q t) := by
  have havg := integral_dualCauchy_circular (n := N) hd (k * q) (fun r => -repeatedPoints q t r)
  simp only [mul_neg, ← sub_eq_add_neg] at havg
  rw [jackEvaluation_rectangular_neg (inv_pos.mpr hd)] at havg
  have he : (∏ j, unitPoint (t j) ^ (N * q)) *
      (mixedMoment (N := N) q (2 * delta) (by positivity) t : ℂ) =
      (-1 : ℂ) ^ (N * (k * q)) *
        (∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
          (∏ i, unitPoint (theta i)) ^ (k * q) *
            (∏ i : Fin N, ∏ r : Fin (2 * (k * q)),
              (1 - star (unitPoint (theta i)) * repeatedPoints q t r)) ∂torusMeasure N) := by
    unfold mixedMoment
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro theta
    have hp := mixed_characteristic_norm_phase theta q t
    push_cast at hp ⊢
    linear_combination (cbetaDensity (2 * delta) (by positivity) theta : ℂ) * hp
  rw [he, havg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

                                                                          
                                                                           
theorem matsumoto_identity (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) (t : Fin k → Angle) :
    (mixedMoment (N := N) q beta hb t : ℂ) = jackMomentIntegrand N k q beta hb t := by
  have hd : 0 < beta / 2 := div_pos hb (by norm_num)
  have h := mixedMoment_phase_identity N k q hd t
  have hp : (beta / 2)⁻¹ = 2 / beta := by field_simp
  have hb' : 2 * (beta / 2) = beta := by ring
  have h' : (∏ j, unitPoint (t j) ^ (N * q)) * (mixedMoment (N := N) q beta hb t : ℂ) =
      jackEvaluation (2 / beta) (div_pos (by norm_num) hb)
        (rectangularSignature N (k * q)) (repeatedPoints q t) := by
    simpa only [hb', hp] using h
  unfold jackMomentIntegrand
  apply (eq_div_iff (mixed_characteristic_phase_ne_zero N q t)).mpr
  linear_combination h'

end CBetaE

end
