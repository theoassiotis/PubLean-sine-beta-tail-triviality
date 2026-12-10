/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularPolynomialTestFunctions

/-! # Linearity of the actual density-weighted polynomial pairing -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

noncomputable def circularPolynomialPairing {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (p : MvPolynomial (Fin n) ℝ) : ℂ :=
  ∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
    circularDeterminantPhase L theta * circularPolynomialEvaluation p theta ∂torusMeasure n

theorem integrable_circularPolynomialPairing {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun theta => (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
      circularDeterminantPhase L theta * circularPolynomialEvaluation p theta) (torusMeasure n) :=
  (((Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))).mul
    (continuous_circularDeterminantPhase L)).mul
      (continuous_circularPolynomialEvaluation p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem circularPolynomialPairing_sub {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    circularPolynomialPairing delta hd L (p - q) =
      circularPolynomialPairing delta hd L p - circularPolynomialPairing delta hd L q := by
  unfold circularPolynomialPairing circularPolynomialEvaluation
  simp only [MvPolynomial.eval₂_sub, mul_sub]
  exact integral_sub (integrable_circularPolynomialPairing hd L p) (integrable_circularPolynomialPairing hd L q)

theorem circularPolynomialPairing_C_mul {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    circularPolynomialPairing delta hd L (MvPolynomial.C c * p) =
      (c : ℂ) * circularPolynomialPairing delta hd L p := by
  unfold circularPolynomialPairing circularPolynomialEvaluation
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Complex.ofRealHom_eq_coe]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun theta => by ring)

theorem circularPolynomialPairing_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n) ℝ) :
    circularPolynomialPairing delta hd L (∑ j ∈ s, p j) =
      ∑ j ∈ s, circularPolynomialPairing delta hd L (p j) := by
  unfold circularPolynomialPairing circularPolynomialEvaluation
  simp only [MvPolynomial.eval₂_sum, mul_sum]
  exact integral_finsetSum s (fun j _ => integrable_circularPolynomialPairing hd L (p j))

end CBetaE

end
