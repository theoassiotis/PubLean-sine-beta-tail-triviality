/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.VandermondeDivisibility
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Polynomial alternation and exact symmetric Vandermonde quotients -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def permutationSignPolynomial {n : ℕ} (e : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (((Equiv.Perm.sign e : ℤ) : ℝ))

theorem permutationSignPolynomial_mul {n : ℕ} (e f : Equiv.Perm (Fin n)) :
    permutationSignPolynomial (e * f) = permutationSignPolynomial e * permutationSignPolynomial f := by
  simp only [permutationSignPolynomial, Units.val_mul, Int.cast_mul, map_mul]

theorem permutationSignPolynomial_swap {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    permutationSignPolynomial (Equiv.swap i j) = -1 := by
  simp only [permutationSignPolynomial, Equiv.Perm.sign_swap hij, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, map_neg, map_one]

theorem permutationSignPolynomial_ne_zero {n : ℕ} (e : Equiv.Perm (Fin n)) : permutationSignPolynomial e ≠ 0 := by
  unfold permutationSignPolynomial
  have hz : (((Equiv.Perm.sign e : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast Units.ne_zero (Equiv.Perm.sign e)
  exact fun h => hz (MvPolynomial.C_injective (Fin n) ℝ (by simpa only [map_zero] using h))

noncomputable def polynomialAlternation {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ e : Equiv.Perm (Fin n), permutationSignPolynomial e * MvPolynomial.rename e p

theorem rename_polynomialAlternation {n : ℕ} (e : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.rename e (polynomialAlternation p) = permutationSignPolynomial e * polynomialAlternation p := by
  unfold polynomialAlternation
  simp only [map_sum, map_mul, permutationSignPolynomial, MvPolynomial.rename_C, MvPolynomial.rename_rename]
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft e)
  intro f
  change permutationSignPolynomial f * MvPolynomial.rename ((e * f : Equiv.Perm (Fin n)) : Fin n → Fin n) p =
    permutationSignPolynomial e * (permutationSignPolynomial (e * f) * MvPolynomial.rename (e * f) p)
  rw [permutationSignPolynomial_mul]
  have he : permutationSignPolynomial e * permutationSignPolynomial e = 1 := by
    have hs : (((Equiv.Perm.sign e : ℤ) : ℝ)) * (((Equiv.Perm.sign e : ℤ) : ℝ)) = 1 := by
      exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign e)
    unfold permutationSignPolynomial
    rw [← MvPolynomial.C.map_mul, hs, map_one]
  rw [← mul_assoc, ← mul_assoc, he, one_mul]

theorem circularVandermonde_dvd_alternation {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    circularVandermonde n ∣ polynomialAlternation p := by
  apply circularVandermonde_dvd_of_swaps
  intro i j hij
  rw [rename_polynomialAlternation, permutationSignPolynomial_swap i j hij, neg_one_mul]

theorem prod_circularPairs {R : Type*} [CommMonoid R] (n : ℕ) (f : Fin n × Fin n → R) :
    (∏ ij ∈ circularPairs n, f ij) = ∏ i : Fin n, ∏ j ∈ Ioi i, f (i, j) := by
  unfold circularPairs
  rw [prod_filter, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  have hi : (univ : Finset (Fin n)).filter (fun j => i < j) = Ioi i := by ext j; simp
  rw [← prod_filter, hi]

theorem circularVandermonde_eq_sign_det (n : ℕ) :
    circularVandermonde n =
      (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : MvPolynomial (Fin n) ℝ)) *
        (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).det := by
  rw [circularVandermonde, prod_circularPairs, Matrix.det_vandermonde, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  ring

theorem rename_circularVandermonde {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MvPolynomial.rename e (circularVandermonde n) = permutationSignPolynomial e * circularVandermonde n := by
  have hd : MvPolynomial.rename e (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).det =
      permutationSignPolynomial e * (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).det := by
    rw [AlgHom.map_det]
    have hm : (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).map
        (MvPolynomial.rename e) =
        (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).submatrix e id := by
      ext i j
      simp only [Matrix.map_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq, map_pow, MvPolynomial.rename_X]
    change ((Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).map
      (MvPolynomial.rename e)).det = _
    rw [hm, Matrix.det_permute]
    congr 1
  rw [circularVandermonde_eq_sign_det, map_mul, hd]
  simp only [map_prod, map_neg, map_one]
  ring

/-- Exact symmetric quotient of a polynomial alternation, rather than a
fraction or a value assigned at a collision. -/
noncomputable def alternationQuotient {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  Classical.choose (circularVandermonde_dvd_alternation p)

theorem alternationQuotient_spec {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialAlternation p = circularVandermonde n * alternationQuotient p :=
  Classical.choose_spec (circularVandermonde_dvd_alternation p)

theorem isSymmetric_alternationQuotient {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (alternationQuotient p).IsSymmetric := by
  intro e
  have h := congrArg (MvPolynomial.rename e) (alternationQuotient_spec p)
  rw [rename_polynomialAlternation, map_mul, rename_circularVandermonde, alternationQuotient_spec p] at h
  apply mul_left_cancel₀ (mul_ne_zero (permutationSignPolynomial_ne_zero e) (circularVandermonde_ne_zero n))
  simpa only [mul_assoc] using h.symm

end CBetaE

end
