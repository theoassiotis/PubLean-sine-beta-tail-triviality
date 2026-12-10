/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ParameterPolynomialAlternation

/-! # The full formal spectral-parameter identity and its coefficient identities -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def formalDifferentialSekiguchiSeed {n : ℕ} (delta : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∑ s : Finset (Fin n), Polynomial.C ((∏ i ∈ s, sekiguchiRowShift i) * mixedPartial s p) *
    ∏ i ∈ univ \ s, Polynomial.C (MvPolynomial.X i ^ (n - 1 - i.val)) *
      (Polynomial.X + Polynomial.C (MvPolynomial.C (delta * (n - 1 - i.val : ℕ))))

theorem eval_formalDifferentialSekiguchiSeed {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    (formalDifferentialSekiguchiSeed delta p).eval (MvPolynomial.C t) = differentialSekiguchiSeed delta t p := by
  simp only [formalDifferentialSekiguchiSeed, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, differentialSekiguchiSeed]
  apply sum_congr rfl
  intro s _
  have hrow (i : Fin n) :
      (MvPolynomial.X i ^ (n - 1 - i.val) : MvPolynomial (Fin n) ℝ) *
          (MvPolynomial.C t + MvPolynomial.C (delta * (n - 1 - i.val : ℕ))) =
        sekiguchiDifferentialRow delta t i := by
    rw [sekiguchiDifferentialRow, map_add]
    ring
  simp_rw [hrow]
  ring

/-- The differential source spectral equation is an identity of polynomials
in the spectral parameter, not only a family of evaluated statements. -/
theorem differentialSekiguchi_formal_spectral_identity {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) :
    parameterPolynomialAlternation (formalDifferentialSekiguchiSeed delta (jackPolynomial delta hd top)) =
      Polynomial.C (circularVandermonde n * jackPolynomial delta hd top) *
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.C (signatureSpectralNode delta top i))) := by
  apply polynomial_eq_of_real_parameter_eval_eq
  intro t
  rw [eval_parameterPolynomialAlternation, eval_formalDifferentialSekiguchiSeed]
  change polynomialAlternation (differentialSekiguchiSeed delta t (symmetricJackPolynomial delta hd top).val) = _
  rw [differentialSekiguchiOperator_spec, differentialSekiguchiOperator_eigenfunction hd t top]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have hprod : (∏ i : Fin n, (MvPolynomial.C (σ := Fin n) t + MvPolynomial.C (signatureSpectralNode delta top i))) =
      MvPolynomial.C (∏ i : Fin n, (signatureSpectralNode delta top i + t)) := by
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_add]
    ring
  rw [hprod]
  ring

/-- Every spectral coefficient identity follows on the literal source Jack
family. Identifying the second one with the circular operator is separate. -/
theorem differentialSekiguchi_coefficient_eigenfunction {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) (k : ℕ) :
    polynomialAlternation ((formalDifferentialSekiguchiSeed delta (jackPolynomial delta hd top)).coeff k) =
      (circularVandermonde n * jackPolynomial delta hd top) *
        (∏ i : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.C (signatureSpectralNode delta top i)))).coeff k := by
  have he := congrArg (fun p : Polynomial (MvPolynomial (Fin n) ℝ) => p.coeff k)
    (differentialSekiguchi_formal_spectral_identity hd top)
  rw [coeff_parameterPolynomialAlternation, Polynomial.coeff_C_mul] at he
  exact he

end CBetaE

end
