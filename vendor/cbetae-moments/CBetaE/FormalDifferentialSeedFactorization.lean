/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FiniteSubsetTwoSums
public import Mathlib.RingTheory.Polynomial.Vieta

/-! # Staircase factorization and exact complement spectral coefficients -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sekiguchiRowProducts_factor {n : ℕ} (s : Finset (Fin n)) :
    (∏ i ∈ s, sekiguchiRowShift i) *
        (∏ i ∈ univ \ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
      (∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)) * ∏ i ∈ s, MvPolynomial.X i := by
  have hm := prod_sdiff (subset_univ s)
    (f := fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val))
  simp only [sekiguchiRowShift, pow_succ, prod_mul_distrib]
  calc
    _ = ((∏ i ∈ univ \ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        ∏ i ∈ s, MvPolynomial.X i ^ (n - 1 - i.val)) * ∏ i ∈ s, MvPolynomial.X i := by ring
    _ = _ := by rw [hm]

noncomputable def spectralComplementPolynomial {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∏ i ∈ univ \ s, (Polynomial.X + Polynomial.C (MvPolynomial.C (delta * (n - 1 - i.val : ℕ))))

theorem formalDifferentialSekiguchiSeed_factor {n : ℕ} (delta : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    formalDifferentialSekiguchiSeed delta p =
      Polynomial.C (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        ∑ s : Finset (Fin n), Polynomial.C ((∏ i ∈ s, MvPolynomial.X i) * mixedPartial s p) *
          spectralComplementPolynomial delta s := by
  rw [formalDifferentialSekiguchiSeed, mul_sum]
  apply sum_congr rfl
  intro s _
  have hcomp : (∏ i ∈ univ \ s,
      Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        (Polynomial.X + Polynomial.C (MvPolynomial.C (delta * (n - 1 - i.val : ℕ))))) =
      Polynomial.C (∏ i ∈ univ \ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        spectralComplementPolynomial delta s := by
    rw [prod_mul_distrib, map_prod]
    rfl
  rw [hcomp]
  have hscalar : ((∏ i ∈ s, sekiguchiRowShift i) * mixedPartial s p) *
      (∏ i ∈ univ \ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
      (∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)) * ((∏ i ∈ s, MvPolynomial.X i) * mixedPartial s p) := by
    calc
      _ = ((∏ i ∈ s, sekiguchiRowShift i) *
          ∏ i ∈ univ \ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) * mixedPartial s p := by ring
      _ = _ := by rw [sekiguchiRowProducts_factor]; ring
  rw [← mul_assoc, ← map_mul, hscalar]
  simp only [map_mul]
  ring

theorem coeff_formalDifferentialSekiguchiSeed_factor {n : ℕ} (delta : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (formalDifferentialSekiguchiSeed delta p).coeff k =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        ∑ s : Finset (Fin n), ((∏ i ∈ s, MvPolynomial.X i) * mixedPartial s p) *
          (spectralComplementPolynomial delta s).coeff k := by
  rw [formalDifferentialSekiguchiSeed_factor, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]

theorem coeff_spectralComplementPolynomial {n : ℕ} (delta : ℝ) (s : Finset (Fin n))
    (k : ℕ) (hk : k ≤ n - s.card) :
    (spectralComplementPolynomial delta s).coeff k =
      ∑ u ∈ (univ \ s).powersetCard (n - s.card - k),
        ∏ i ∈ u, MvPolynomial.C (delta * (n - 1 - i.val : ℕ)) := by
  have hc : (univ \ s).card = n - s.card := by rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
  rw [spectralComplementPolynomial, Finset.prod_X_add_C_coeff _ _ (by omega), hc]

theorem coeff_spectralComplementPolynomial_eq_zero {n : ℕ} (delta : ℝ) (s : Finset (Fin n))
    (k : ℕ) (hk : n - s.card < k) : (spectralComplementPolynomial delta s).coeff k = 0 := by
  have hc : (univ \ s).card = n - s.card := by rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _)
  simpa only [Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, hc] using hk

end CBetaE

end
