/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularLoopIdentity

/-! # Full circular projection of the source Jack family onto a rectangle

The surviving value is the actual density mass. Evaluating that mass by the
Dyson normalization formula is a separate theorem obligation.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem circularPolynomialPairing_jack {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    circularPolynomialPairing delta hd L (jackPolynomial delta hd top) =
      circularJackRectangleIntegral delta hd L top := by
  unfold circularPolynomialPairing circularJackRectangleIntegral circularJackRectangleIntegrand
  simp only [circularDeterminantPhase_eq, circularPolynomialEvaluation, eval₂_jackPolynomial]

theorem circularJackRectangleIntegral_spectral_constraint {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    ((jackCircularEigenvalue delta top : ℂ) - (L : ℂ) * (rowSum top.val : ℂ)) *
      circularJackRectangleIntegral delta hd L top = 0 := by
  have h := circularPolynomialPairing_operator hd L (symmetricJackPolynomial delta hd top)
  rw [circularJackOperator_jackPolynomial hd top, circularPolynomialPairing_C_mul] at h
  have he : (∑ i, circularPolynomialPairing delta hd L (jackEuler i (jackPolynomial delta hd top))) =
      (rowSum top.val : ℂ) * circularPolynomialPairing delta hd L (jackPolynomial delta hd top) := by
    rw [← circularPolynomialPairing_sum, sum_jackEuler_source hd top, circularPolynomialPairing_C_mul]
    push_cast
    rfl
  change (jackCircularEigenvalue delta top : ℂ) * circularPolynomialPairing delta hd L (jackPolynomial delta hd top) =
    (L : ℂ) * ∑ i, circularPolynomialPairing delta hd L (jackEuler i (jackPolynomial delta hd top)) at h
  rw [he, circularPolynomialPairing_jack hd L top] at h
  linear_combination h

theorem circularJackRectangleIntegral_eq_zero_same_degree {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) (hdegree : rowSum top.val = n * L)
    (hne : top ≠ constantSignature n L) : circularJackRectangleIntegral delta hd L top = 0 := by
  have hscalar : ((jackCircularEigenvalue delta top : ℂ) - (L : ℂ) * (rowSum top.val : ℂ)) =
      ((jackCircularEigenvalue delta top - (n : ℝ) * (L : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hdegree]
    push_cast
    ring
  have hg : jackCircularEigenvalue delta top - (n : ℝ) * (L : ℝ) ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (jackCircularEigenvalue_rectangle_lt hd top L hdegree hne))
  have h := circularJackRectangleIntegral_spectral_constraint hd L top
  rw [hscalar] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hg)

theorem circularJackRectangleIntegral_eq_zero_of_ne_rectangle {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) (hne : top ≠ constantSignature n L) :
    circularJackRectangleIntegral delta hd L top = 0 := by
  by_cases hdegree : rowSum top.val = n * L
  · exact circularJackRectangleIntegral_eq_zero_same_degree hd L top hdegree hne
  · exact circularJackRectangleIntegral_eq_zero_of_degree_ne delta hd L top hdegree

/-- Exact full rectangular projection, with the original Gamma-weighted
density mass retained explicitly rather than assumed to equal one. -/
theorem circularJackRectangleIntegral_projection {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    circularJackRectangleIntegral delta hd L top =
      if top = constantSignature n L then
        (∫ theta : Fin n → Angle, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) ∂torusMeasure n)
      else 0 := by
  split_ifs with he
  · subst top
    exact circularJackRectangleIntegral_rectangle delta hd L
  · exact circularJackRectangleIntegral_eq_zero_of_ne_rectangle hd L top he

end CBetaE

end
