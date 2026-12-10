/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SpectralCoefficientWeights

/-! # Alternating the second differential coefficient on the source Jack family -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem polynomialAlternation_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    polynomialAlternation (p + q) = polynomialAlternation p + polynomialAlternation q := by
  simp only [polynomialAlternation, map_add, mul_add, sum_add_distrib]

theorem polynomialAlternation_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    polynomialAlternation (p - q) = polynomialAlternation p - polynomialAlternation q := by
  simp only [polynomialAlternation, map_sub, mul_sub, sum_sub_distrib]

theorem polynomialAlternation_C_mul {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialAlternation (MvPolynomial.C c * p) = MvPolynomial.C c * polynomialAlternation p := by
  unfold polynomialAlternation
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  rw [map_mul, MvPolynomial.rename_C]
  ring

theorem polynomialAlternation_staircase_mul_symmetric {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) :
    polynomialAlternation ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) * p) =
      circularVandermonde n * p := by
  rw [polynomialAlternation_mul_symmetric _ _ hp]
  have he : polynomialAlternation (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
      circularVandermonde n := by
    simpa only [MvPolynomial.C_0, add_zero] using polynomialAlternation_staircase (n := n) 0
  rw [he]

theorem polynomialAlternation_source_secondCoefficient {n : ℕ} (hn : 2 ≤ n) {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) :
    polynomialAlternation ((formalDifferentialSekiguchiSeed delta (jackPolynomial delta hd top)).coeff (n - 2)) =
      MvPolynomial.C (delta ^ 2 * staircasePairSum n + delta * staircaseSum n * (rowSum top.val : ℝ)) *
          (circularVandermonde n * jackPolynomial delta hd top) -
        MvPolynomial.C delta * (∑ i, jackEuler i (circularVandermonde n) * jackEuler i (jackPolynomial delta hd top)) +
        polynomialAlternation
          ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
            ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 (jackPolynomial delta hd top))) := by
  let p := jackPolynomial delta hd top
  let m : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)
  let w := ∑ i : Fin n, MvPolynomial.C ((n - 1 - i.val : ℕ) : ℝ) * jackEuler i p
  let q := ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 p)
  change polynomialAlternation ((formalDifferentialSekiguchiSeed delta p).coeff (n - 2)) = _
  rw [coeff_formalDifferentialSekiguchiSeed_second hn delta p, sum_pair_staircase_weights,
    sum_coordinate_complement_staircase, sum_jackEuler_source hd top]
  have hpoly : m * (p * MvPolynomial.C (delta ^ 2 * staircasePairSum n) +
      (MvPolynomial.C (delta * staircaseSum n) * (MvPolynomial.C (rowSum top.val : ℝ) * p) -
        MvPolynomial.C delta * w) + q) =
      MvPolynomial.C (delta ^ 2 * staircasePairSum n + delta * staircaseSum n * (rowSum top.val : ℝ)) * (m * p) -
        MvPolynomial.C delta * (m * w) + m * q := by
    simp only [map_add, map_mul, map_pow]
    ring
  change polynomialAlternation (m * (p * MvPolynomial.C (delta ^ 2 * staircasePairSum n) +
      (MvPolynomial.C (delta * staircaseSum n) * (MvPolynomial.C (rowSum top.val : ℝ) * p) -
        MvPolynomial.C delta * w) + q)) = _
  rw [hpoly, polynomialAlternation_add, polynomialAlternation_sub,
    polynomialAlternation_C_mul, polynomialAlternation_C_mul]
  have hp : p.IsSymmetric := isSymmetric_jackPolynomial hd top
  have hmp : polynomialAlternation (m * p) = circularVandermonde n * p :=
    polynomialAlternation_staircase_mul_symmetric p hp
  have hmw : polynomialAlternation (m * w) = ∑ i, jackEuler i (circularVandermonde n) * jackEuler i p :=
    polynomialAlternation_staircase_Euler p hp
  rw [hmp, hmw]

end CBetaE

end
