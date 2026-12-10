/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensityLogGradient
public import CBetaE.CircularPolynomialTestFunctions

/-! # Exact identification of the density drift with the circular pair operator -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_offDiagonal_eq_circularPairs {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, f i j) =
      ∑ p ∈ circularPairs n, (f p.1 p.2 + f p.2 p.1) := by
  have hs (i : Fin n) : (∑ j ∈ univ.erase i, f i j) =
      (∑ j : Fin n, if i < j then f i j else 0) +
        ∑ j : Fin n, if j < i then f i j else 0 := by
    have he : univ.erase i = univ.filter (fun j : Fin n => j ≠ i) := by ext j; simp
    rw [he, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  simp_rw [hs]
  rw [sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0 := by rw [sum_comm]
  rw [hswap, ← sum_add_distrib, sum_circularPairs]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp

theorem eval₂_circularJackOperator {n : ℕ} (delta : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (z : Fin n → ℂ)
    (hz : Function.Injective z) :
    MvPolynomial.eval₂ Complex.ofRealHom z (circularJackOperator delta p) =
      (∑ i, MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler i (jackEuler i p.val))) +
        (delta : ℂ) * ∑ ij ∈ circularPairs n,
          (z ij.1 + z ij.2) / (z ij.1 - z ij.2) *
            (MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler ij.1 p.val) -
              MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler ij.2 p.val)) := by
  have h := eval₂_clearedCircularJackOperator delta p.val z hz
  rw [clearedCircularJackOperator_eq_mul, MvPolynomial.eval₂_mul] at h
  apply mul_left_cancel₀ _ h
  simp only [circularVandermonde, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
  apply prod_ne_zero_iff.mpr
  intro ij hij
  exact sub_ne_zero.mpr (hz.ne (ne_of_lt (mem_filter.mp hij).2))

theorem sum_densityGradient_Euler {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (theta : Fin n → Angle) :
    (∑ i, (cbetaDensityGradient delta i theta : ℂ) *
      circularPolynomialEvaluation (jackEuler i p.val) theta) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
          (circularPolynomialEvaluation (circularJackOperator delta p) theta -
            ∑ i, circularPolynomialEvaluation (jackEuler i (jackEuler i p.val)) theta) := by
  by_cases hn : Function.Injective theta
  · have he := eval₂_circularJackOperator delta p (fun i => unitPoint (theta i))
      (unitPoint_injective.comp hn)
    change circularPolynomialEvaluation (circularJackOperator delta p) theta =
      (∑ i, circularPolynomialEvaluation (jackEuler i (jackEuler i p.val)) theta) +
        (delta : ℂ) * ∑ ij ∈ circularPairs n,
          (unitPoint (theta ij.1) + unitPoint (theta ij.2)) /
            (unitPoint (theta ij.1) - unitPoint (theta ij.2)) *
              (circularPolynomialEvaluation (jackEuler ij.1 p.val) theta -
                circularPolynomialEvaluation (jackEuler ij.2 p.val) theta) at he
    rw [he]
    simp_rw [cbetaDensityGradient_eq_log hd]
    simp only [mul_sum, sum_mul]
    have hpairs := sum_offDiagonal_eq_circularPairs n (fun i j =>
      (2 * (Real.pi : ℂ) * Complex.I) * delta *
        (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
          ((unitPoint (theta i) + unitPoint (theta j)) / (unitPoint (theta i) - unitPoint (theta j))) *
            circularPolynomialEvaluation (jackEuler i p.val) theta)
    rw [hpairs]
    simp only [add_sub_cancel_left, mul_sum]
    apply sum_congr rfl
    intro ij hij
    have hswap : (unitPoint (theta ij.2) + unitPoint (theta ij.1)) /
        (unitPoint (theta ij.2) - unitPoint (theta ij.1)) =
          -((unitPoint (theta ij.1) + unitPoint (theta ij.2)) /
            (unitPoint (theta ij.1) - unitPoint (theta ij.2))) := by
      rw [add_comm, ← neg_sub, div_neg]
    rw [hswap]
    ring
  · have hw : cbetaDensity (2 * delta) (by positivity) theta = 0 := by
      exact le_antisymm (le_of_not_gt (mt (cbetaDensity_pos_iff_injective (by positivity) theta).mp hn))
        (cbetaDensity_nonneg (by positivity) theta)
    simp only [cbetaDensityGradient_eq_zero_of_not_injective hd theta _ hn, hw,
      Complex.ofReal_zero, zero_mul, mul_zero, sum_const_zero]

end CBetaE

end
