/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensityIntegrationByParts

/-! # Polynomial and determinant-phase test functions for circular integration -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def circularPolynomialEvaluation {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (theta : Fin n → Angle) : ℂ :=
  MvPolynomial.eval₂ Complex.ofRealHom (fun i => unitPoint (theta i)) p

theorem continuous_circularPolynomialEvaluation {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (circularPolynomialEvaluation p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : circularPolynomialEvaluation (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) =
        fun _ : Fin n → Angle => Complex.ofRealHom c := by
      funext theta
      exact MvPolynomial.eval₂_C _ _ _
    rw [he]
    exact continuous_const
  | add p q hp hq =>
    convert hp.add hq using 1
    funext theta
    exact MvPolynomial.eval₂_add _ _
  | mul_X p j hp =>
    convert hp.mul (continuous_unitPoint.comp (continuous_apply j)) using 1
    funext theta
    simp only [circularPolynomialEvaluation, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Pi.mul_apply, Function.comp_apply]

theorem circularPolynomialEvaluation_update {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : ℝ) :
    circularPolynomialEvaluation p (Function.update theta i (t : Angle)) =
      polynomialAngularSlice p (fun j => unitPoint (theta j)) i t := by
  unfold circularPolynomialEvaluation polynomialAngularSlice
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

theorem hasDerivAt_circularPolynomialEvaluation {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circularPolynomialEvaluation p (Function.update theta i (x : Angle)))
      ((2 * (Real.pi : ℂ) * Complex.I) *
        circularPolynomialEvaluation (jackEuler i p) (Function.update theta i (t : Angle))) t := by
  have he : (fun x : ℝ => circularPolynomialEvaluation p (Function.update theta i (x : Angle))) =
      polynomialAngularSlice p (fun j => unitPoint (theta j)) i :=
    funext (circularPolynomialEvaluation_update p theta i)
  rw [he, circularPolynomialEvaluation_update]
  exact hasDerivAt_polynomialAngularSlice p _ i t

noncomputable def circularDeterminantPhase {n : ℕ} (L : ℕ) (theta : Fin n → Angle) : ℂ :=
  star (circularPolynomialEvaluation (jackPolynomial 1 (by norm_num) (constantSignature n L)) theta)

theorem circularDeterminantPhase_eq {n : ℕ} (L : ℕ) (theta : Fin n → Angle) :
    circularDeterminantPhase L theta = (∏ i, star (unitPoint (theta i))) ^ L := by
  simp only [circularDeterminantPhase, circularPolynomialEvaluation,
    jackPolynomial_constantSignature (by norm_num : (0 : ℝ) < 1),
    MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    star_prod, star_pow]

theorem continuous_circularDeterminantPhase {n : ℕ} (L : ℕ) :
    Continuous (circularDeterminantPhase (n := n) L) :=
  (continuous_circularPolynomialEvaluation _).star

theorem hasDerivAt_circularDeterminantPhase {n : ℕ} (L : ℕ)
    (theta : Fin n → Angle) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circularDeterminantPhase L (Function.update theta i (x : Angle)))
      (-(2 * (Real.pi : ℂ) * Complex.I) * (L : ℂ) *
        circularDeterminantPhase L (Function.update theta i (t : Angle))) t := by
  have h := (hasDerivAt_circularPolynomialEvaluation
    (jackPolynomial 1 (by norm_num) (constantSignature n L)) theta i t).star
  have he : circularPolynomialEvaluation
      (jackEuler i (jackPolynomial 1 (by norm_num) (constantSignature n L)))
      (Function.update theta i (t : Angle)) =
      (L : ℂ) * circularPolynomialEvaluation
        (jackPolynomial 1 (by norm_num) (constantSignature n L)) (Function.update theta i (t : Angle)) := by
    unfold circularPolynomialEvaluation
    rw [jackEuler_rectangle (by norm_num : (0 : ℝ) < 1), MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rfl
  rw [he] at h
  convert h using 1
  · funext x
    rfl
  · change -(2 * (Real.pi : ℂ) * Complex.I) * (L : ℂ) *
      star (circularPolynomialEvaluation (jackPolynomial 1 (by norm_num) (constantSignature n L))
        (Function.update theta i (t : Angle))) = _
    simp only [star_mul, Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring

end CBetaE

end
