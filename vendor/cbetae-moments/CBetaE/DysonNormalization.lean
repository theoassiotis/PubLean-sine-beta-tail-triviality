/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonRealIntegral

/-! # The printed CbetaE Gamma factor gives total mass one -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem cbetaDensity_eq_dysonVandermondeSquare_rpow {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) :
    cbetaDensity beta hb theta = cbetaNormalization n beta * dysonVandermondeSquare theta ^ (beta / 2) := by
  rw [cbetaDensity_eq_prod_circularPairs]
  unfold dysonVandermondeSquare
  rw [real_rpow_finsetProd _ _ (fun _ _ => sq_nonneg _) (beta / 2)]
  congr 1
  apply prod_congr rfl
  intro ij hij
  rw [← Real.rpow_natCast_mul (norm_nonneg _) 2 (beta / 2)]
  congr 1
  ring

/-- Dyson normalization for the literal density and its original Gamma
coefficient, in every finite rank and at every positive real beta. -/
theorem integral_cbetaDensity (n : ℕ) {beta : ℝ} (hb : 0 < beta) :
    (∫ theta : Fin n → Angle, cbetaDensity beta hb theta ∂torusMeasure n) = 1 := by
  simp_rw [cbetaDensity_eq_dysonVandermondeSquare_rpow hb]
  rw [integral_const_mul, integral_dysonVandermondeSquare_rpow n (div_pos hb (by norm_num))]
  unfold cbetaNormalization
  rw [show (n : ℝ) * (beta / 2) + 1 = 1 + n * beta / 2 by ring,
    show beta / 2 + 1 = 1 + beta / 2 by ring]
  have hg : Real.Gamma (1 + beta / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn : Real.Gamma (1 + n * beta / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

theorem integral_complex_cbetaDensity (n : ℕ) {beta : ℝ} (hb : 0 < beta) :
    (∫ theta : Fin n → Angle, (cbetaDensity beta hb theta : ℂ) ∂torusMeasure n) = 1 := by
  rw [integral_complex_ofReal, integral_cbetaDensity n hb, Complex.ofReal_one]

/-- The normalized rectangular projection has value one on
the rectangle and zero on every other source signature. -/
theorem circularJackRectangleIntegral_normalized_projection {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    circularJackRectangleIntegral delta hd L top = if top = constantSignature n L then 1 else 0 := by
  rw [circularJackRectangleIntegral_projection hd L top, integral_complex_cbetaDensity n (by positivity)]

end CBetaE

end
