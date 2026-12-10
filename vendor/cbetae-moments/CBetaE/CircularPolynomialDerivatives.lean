/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackCircularEigenfunction
public import CBetaE.Torus
public import CBetaE.CircularJackPairAction
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Coordinate derivatives of the actual polynomial evaluations on the circle -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem hasDerivAt_unitPoint_coe (x : ℝ) :
    HasDerivAt (fun t : ℝ => unitPoint (t : Angle))
      ((2 * (Real.pi : ℂ) * Complex.I) * unitPoint (x : Angle)) x := by
  simpa only [unitPoint, Int.cast_one, mul_one, Complex.ofReal_one, div_one] using
    hasDerivAt_fourier (1 : ℝ) (1 : ℤ) x

noncomputable def polynomialAngularSlice {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (i : Fin n) (t : ℝ) : ℂ :=
  MvPolynomial.eval₂ Complex.ofRealHom (Function.update z i (unitPoint (t : Angle))) p

theorem jackEuler_X {n : ℕ} (i j : Fin n) :
    jackEuler i (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) = if j = i then MvPolynomial.X j else 0 := by
  by_cases he : j = i
  · subst j
    simp only [ite_true, jackEuler, MvPolynomial.pderiv_X_self, mul_one]
  · simp only [he, ite_false, jackEuler, MvPolynomial.pderiv_X_of_ne he, mul_zero]

/-- In coordinates measured in turns, the angular derivative is 2*pi*I
times the evaluation of the Euler derivative. Other coordinates are fixed. -/
theorem hasDerivAt_polynomialAngularSlice {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (i : Fin n) (x : ℝ) :
    HasDerivAt (polynomialAngularSlice p z i)
      ((2 * (Real.pi : ℂ) * Complex.I) * polynomialAngularSlice (jackEuler i p) z i x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : jackEuler i (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = 0 := by
      simp only [jackEuler, MvPolynomial.pderiv_C, mul_zero]
    have hfun : polynomialAngularSlice (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) z i =
        fun _ : ℝ => Complex.ofRealHom c := by
      funext t
      simp only [polynomialAngularSlice, MvPolynomial.eval₂_C]
    rw [he, hfun]
    simp only [polynomialAngularSlice, MvPolynomial.eval₂_zero, mul_zero]
    exact hasDerivAt_const x (Complex.ofRealHom c)
  | add p q hp hq =>
    have he := hp.add hq
    convert he using 1
    · funext t
      exact MvPolynomial.eval₂_add _ _
    · simp only [jackEuler_add, polynomialAngularSlice, MvPolynomial.eval₂_add]
      ring
  | mul_X p j hp =>
    have hcoord : HasDerivAt (fun t : ℝ => Function.update z i (unitPoint (t : Angle)) j)
        (if j = i then (2 * (Real.pi : ℂ) * Complex.I) * unitPoint (x : Angle) else 0) x := by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, ite_true] using hasDerivAt_unitPoint_coe x
      · simp only [Function.update_of_ne hj, hj, ite_false]
        exact hasDerivAt_const x (z j)
    have he := hp.mul hcoord
    convert he using 1
    · funext t
      simp only [polynomialAngularSlice, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.mul_apply]
    · simp only [jackEuler_mul, jackEuler_X, polynomialAngularSlice, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      by_cases hj : j = i
      · simp only [hj, ite_true, MvPolynomial.eval₂_X, Function.update_self]
        ring
      · simp only [hj, ite_false, MvPolynomial.eval₂_zero, mul_zero, add_zero]
        ring

theorem hasDerivAt_polynomialAngularSlice_second {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (i : Fin n) (x : ℝ) :
    HasDerivAt
      (fun t => (2 * (Real.pi : ℂ) * Complex.I) * polynomialAngularSlice (jackEuler i p) z i t)
      ((2 * (Real.pi : ℂ) * Complex.I) ^ 2 * polynomialAngularSlice (jackEuler i (jackEuler i p)) z i x) x := by
  convert (hasDerivAt_polynomialAngularSlice (jackEuler i p) z i x).const_mul
    (2 * (Real.pi : ℂ) * Complex.I) using 1; ring

theorem hasDerivAt_star_polynomialAngularSlice {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (i : Fin n) (x : ℝ) :
    HasDerivAt (fun t => star (polynomialAngularSlice p z i t))
      (-(2 * (Real.pi : ℂ) * Complex.I) * star (polynomialAngularSlice (jackEuler i p) z i x)) x := by
  have he := (hasDerivAt_polynomialAngularSlice p z i x).star
  convert he using 1
  simp only [star_mul, Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

end CBetaE

end
