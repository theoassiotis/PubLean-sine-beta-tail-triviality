/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularGradientOperator
public import CBetaE.CircularPolynomialPairing

/-! # The weighted circular loop identity with the actual ensemble density -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

noncomputable def circularDriftPairing {n : ℕ} (delta : ℝ) (L : ℕ)
    (i : Fin n) (p : MvPolynomial (Fin n) ℝ) : ℂ :=
  ∫ theta, (cbetaDensityGradient delta i theta : ℂ) *
    (circularDeterminantPhase L theta * circularPolynomialEvaluation p theta) ∂torusMeasure n

theorem circularDriftPairing_Euler {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    circularDriftPairing delta L i (jackEuler i p) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        (circularPolynomialPairing delta hd L (jackEuler i (jackEuler i p)) -
          (L : ℂ) * circularPolynomialPairing delta hd L (jackEuler i p)) := by
  let q := jackEuler i (jackEuler i p) - MvPolynomial.C (L : ℝ) * jackEuler i p
  have heval (theta : Fin n → Angle) : circularPolynomialEvaluation q theta =
      circularPolynomialEvaluation (jackEuler i (jackEuler i p)) theta -
        (L : ℂ) * circularPolynomialEvaluation (jackEuler i p) theta := by
    simp only [q, circularPolynomialEvaluation, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C]
    rfl
  have h := integral_cbetaDensity_parts hd i
    (fun theta => circularDeterminantPhase L theta * circularPolynomialEvaluation (jackEuler i p) theta)
    (fun theta => (2 * (Real.pi : ℂ) * Complex.I) *
      (circularDeterminantPhase L theta * circularPolynomialEvaluation q theta))
    ((continuous_circularDeterminantPhase L).mul (continuous_circularPolynomialEvaluation _))
    (((continuous_circularDeterminantPhase L).mul (continuous_circularPolynomialEvaluation q)).const_mul _)
    (fun theta t => by
      have hp := (hasDerivAt_circularDeterminantPhase L theta i t).mul
        (hasDerivAt_circularPolynomialEvaluation (jackEuler i p) theta i t)
      rw [heval]
      convert hp using 1; ring)
  change circularDriftPairing delta L i (jackEuler i p) = _ at h
  have hi : (∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
      ((2 * (Real.pi : ℂ) * Complex.I) *
        (circularDeterminantPhase L theta * circularPolynomialEvaluation q theta)) ∂torusMeasure n) =
        (2 * (Real.pi : ℂ) * Complex.I) * circularPolynomialPairing delta hd L q := by
    unfold circularPolynomialPairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun theta => by ring)
  rw [hi] at h
  rw [h]
  dsimp only [q]
  rw [circularPolynomialPairing_sub, circularPolynomialPairing_C_mul]
  push_cast
  ring

theorem sum_circularDriftPairing_Euler {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    (∑ i, circularDriftPairing delta L i (jackEuler i p.val)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (circularPolynomialPairing delta hd L (circularJackOperator delta p) -
          ∑ i, circularPolynomialPairing delta hd L (jackEuler i (jackEuler i p.val))) := by
  have hi (i : Fin n) (_ : i ∈ univ) := integrable_cbetaDensityGradient_mul hd i
    (fun theta => circularDeterminantPhase L theta * circularPolynomialEvaluation (jackEuler i p.val) theta)
    ((continuous_circularDeterminantPhase L).mul (continuous_circularPolynomialEvaluation _))
  let q := circularJackOperator delta p - ∑ i, jackEuler i (jackEuler i p.val)
  have hpoint (theta : Fin n → Angle) :
      (∑ i, (cbetaDensityGradient delta i theta : ℂ) *
        (circularDeterminantPhase L theta * circularPolynomialEvaluation (jackEuler i p.val) theta)) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ((cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
            circularDeterminantPhase L theta * circularPolynomialEvaluation q theta) := by
    calc
      _ = circularDeterminantPhase L theta *
          ∑ i, (cbetaDensityGradient delta i theta : ℂ) *
            circularPolynomialEvaluation (jackEuler i p.val) theta := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [sum_densityGradient_Euler hd]
        simp only [q, circularPolynomialEvaluation, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum]
        ring
  have he : (∑ i, circularDriftPairing delta L i (jackEuler i p.val)) =
      (2 * (Real.pi : ℂ) * Complex.I) * circularPolynomialPairing delta hd L q := by
    unfold circularDriftPairing circularPolynomialPairing
    rw [← integral_finsetSum univ hi, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [he]
  dsimp only [q]
  rw [circularPolynomialPairing_sub, circularPolynomialPairing_sum]

theorem circularPolynomialPairing_operator {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    circularPolynomialPairing delta hd L (circularJackOperator delta p) =
      (L : ℂ) * ∑ i, circularPolynomialPairing delta hd L (jackEuler i p.val) := by
  have h := sum_circularDriftPairing_Euler hd L p
  simp_rw [circularDriftPairing_Euler hd] at h
  simp only [mul_sub, sum_sub_distrib, ← mul_sum] at h
  have hz : (2 * (Real.pi : ℂ) * Complex.I) *
      (circularPolynomialPairing delta hd L (circularJackOperator delta p) -
        (L : ℂ) * ∑ i, circularPolynomialPairing delta hd L (jackEuler i p.val)) = 0 := by
    linear_combination -h
  have hw : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw)

end CBetaE

end
