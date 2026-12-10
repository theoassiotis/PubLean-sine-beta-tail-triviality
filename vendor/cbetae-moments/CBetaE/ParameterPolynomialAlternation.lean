/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AlternatingEulerGradient
public import Mathlib.Algebra.Polynomial.Roots

/-! # A formal scalar parameter and coefficientwise polynomial alternation -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem polynomial_eq_of_real_parameter_eval_eq {n : ℕ}
    (p q : Polynomial (MvPolynomial (Fin n) ℝ))
    (he : ∀ t : ℝ, p.eval (MvPolynomial.C t) = q.eval (MvPolynomial.C t)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (MvPolynomial.C_injective (Fin n) ℝ)).mono
  rintro _ ⟨t, rfl⟩
  exact he t

noncomputable def parameterPolynomialAlternation {n : ℕ}
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) : Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∑ e : Equiv.Perm (Fin n), Polynomial.C (permutationSignPolynomial e) *
    p.map (MvPolynomial.rename e).toRingHom

theorem coeff_parameterPolynomialAlternation {n : ℕ}
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) (k : ℕ) :
    (parameterPolynomialAlternation p).coeff k = polynomialAlternation (p.coeff k) := by
  simp only [parameterPolynomialAlternation, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, polynomialAlternation, AlgHom.toRingHom_eq_coe]
  rfl

theorem eval_parameterPolynomialAlternation {n : ℕ}
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) (t : ℝ) :
    (parameterPolynomialAlternation p).eval (MvPolynomial.C t) =
      polynomialAlternation (p.eval (MvPolynomial.C t)) := by
  unfold parameterPolynomialAlternation polynomialAlternation
  rw [Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro e _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have he : (p.map (MvPolynomial.rename e).toRingHom).eval (MvPolynomial.C t) =
      MvPolynomial.rename e (p.eval (MvPolynomial.C t)) := by
    have hr := Polynomial.eval_map_apply (f := (MvPolynomial.rename e).toRingHom) (p := p) (MvPolynomial.C t)
    change (p.map (MvPolynomial.rename e).toRingHom).eval (MvPolynomial.rename e (MvPolynomial.C t)) =
      MvPolynomial.rename e (p.eval (MvPolynomial.C t)) at hr
    rw [MvPolynomial.rename_C] at hr
    exact hr
  rw [he]

end CBetaE

end
