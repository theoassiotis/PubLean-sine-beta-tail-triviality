/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AlternatingSecondCoefficient

/-! # The circular source eigenfunction with its extracted spectral expression -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem twice_alternating_source_Euler_pairs {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    2 * polynomialAlternation
        ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
          ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 (jackPolynomial delta hd top))) =
      circularVandermonde n *
        (MvPolynomial.C ((rowSum top.val : ℝ) ^ 2) * jackPolynomial delta hd top -
          ∑ i, jackEuler i (jackEuler i (jackPolynomial delta hd top))) := by
  let p := jackPolynomial delta hd top
  let m : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)
  let q := ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 p)
  let s := ∑ i, jackEuler i (jackEuler i p)
  have hEuler := jackEuler_total_squared p
  rw [sum_jackEuler_source_squared hd top] at hEuler
  have hpair : 2 * q = MvPolynomial.C ((rowSum top.val : ℝ) ^ 2) * p - s := by
    change MvPolynomial.C ((rowSum top.val : ℝ) ^ 2) * p = s + 2 * q at hEuler
    linear_combination -hEuler
  have hsym : (MvPolynomial.C ((rowSum top.val : ℝ) ^ 2) * p - s).IsSymmetric := by
    have hp : p.IsSymmetric := isSymmetric_jackPolynomial hd top
    have hs : s.IsSymmetric := isSymmetric_sum_jackEuler_squared p hp
    intro e
    rw [map_sub, map_mul, MvPolynomial.rename_C, hp e, hs e]
  have he := congrArg (fun r : MvPolynomial (Fin n) ℝ => polynomialAlternation (m * r)) hpair
  have hleft : polynomialAlternation (m * (2 * q)) = 2 * polynomialAlternation (m * q) := by
    have hp : m * (2 * q) = MvPolynomial.C (2 : ℝ) * (m * q) := by rw [map_ofNat]; ring
    rw [hp, polynomialAlternation_C_mul, map_ofNat]
  rw [hleft, polynomialAlternation_staircase_mul_symmetric _ hsym] at he
  exact he

noncomputable def circularSpectralExpression {n : ℕ} (delta : ℝ) (top : Signature n) : ℝ :=
  (rowSum top.val : ℝ) ^ 2 + 2 * delta * staircaseSum n * (rowSum top.val : ℝ) +
    2 * delta ^ 2 * staircasePairSum n -
    2 * (∑ ij ∈ circularPairs n, signatureSpectralNode delta top ij.1 * signatureSpectralNode delta top ij.2) -
    delta * ((n - 1 : ℕ) : ℝ) * (rowSum top.val : ℝ)

/-- Second spectral coefficient plus Euler homogeneity gives the circular
source eigenfunction with an explicit scalar. Its comparison with the
sum-of-squares circular spectral value is an independent arithmetic lemma. -/
theorem clearedCircularJackOperator_source_spectralExpression {n : ℕ} (hn : 2 ≤ n)
    {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    clearedCircularJackOperator delta (jackPolynomial delta hd top) =
      circularVandermonde n * MvPolynomial.C (circularSpectralExpression delta top) * jackPolynomial delta hd top := by
  have hcoef := differentialSekiguchi_coefficient_eigenfunction hd top (n - 2)
  rw [polynomialAlternation_source_secondCoefficient hn hd top, coeff_sourceSpectralProduct_second hn delta top] at hcoef
  have hpairs := twice_alternating_source_Euler_pairs hd top
  rw [clearedCircularJackOperator_gradient, sum_jackEuler_source hd top, circularSpectralExpression]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat] at hcoef hpairs ⊢
  linear_combination -2 * hcoef + hpairs

end CBetaE

end
