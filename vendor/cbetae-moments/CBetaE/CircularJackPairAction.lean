/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularJackDivisibility
public import Mathlib.Algebra.Ring.GeomSum

/-! # Exact circular interaction on a symmetrized two-variable monomial

The finite geometric sum gives the explicit collision-free pair term used
in a monomial coefficient computation. No general Jack eigenfunction is
assumed or asserted.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem jackEuler_add {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    jackEuler i (p + q) = jackEuler i p + jackEuler i q := by
  unfold jackEuler
  rw [map_add, mul_add]

theorem jackEuler_pow_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℕ) :
    jackEuler i ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ a * MvPolynomial.X j ^ b) =
      MvPolynomial.C (a : ℝ) * (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b) := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [jackEuler_monomial]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, add_zero]

theorem pow_pair_sub_eq_geometric {R : Type*} [CommRing R] (x y : R) (a b : ℕ) (hba : b ≤ a) :
    x ^ a * y ^ b - x ^ b * y ^ a =
      (x - y) * (x ^ b * y ^ b) * ∑ k ∈ range (a - b), x ^ k * y ^ (a - b - 1 - k) := by
  have hg := geom_sum₂_mul x y (a - b)
  calc
    _ = (x ^ b * y ^ b) * (x ^ (a - b) - y ^ (a - b)) := by
      have hx : x ^ a = x ^ b * x ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le hba]
      have hy : y ^ a = y ^ b * y ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le hba]
      rw [hx, hy]
      ring
    _ = _ := by rw [← hg]; ring

theorem jackEuler_pair_symmetrized {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℕ) (hba : b ≤ a) :
    jackEuler i ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ a * MvPolynomial.X j ^ b +
      MvPolynomial.X i ^ b * MvPolynomial.X j ^ a) -
      jackEuler j (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b + MvPolynomial.X i ^ b * MvPolynomial.X j ^ a) =
        (MvPolynomial.X i - MvPolynomial.X j) * MvPolynomial.C ((a : ℝ) - b) *
          (MvPolynomial.X i ^ b * MvPolynomial.X j ^ b) *
            ∑ k ∈ range (a - b), MvPolynomial.X i ^ k * MvPolynomial.X j ^ (a - b - 1 - k) := by
  have he (r s : ℕ) :
      jackEuler j ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ r * MvPolynomial.X j ^ s) =
        MvPolynomial.C (s : ℝ) * (MvPolynomial.X i ^ r * MvPolynomial.X j ^ s) := by
    have h := jackEuler_pow_pair j i hij.symm s r
    simpa only [mul_comm (MvPolynomial.X j ^ s)] using h
  rw [jackEuler_add, jackEuler_add, jackEuler_pow_pair i j hij, jackEuler_pow_pair i j hij, he, he]
  calc
    _ = MvPolynomial.C ((a : ℝ) - b) *
        (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b - MvPolynomial.X i ^ b * MvPolynomial.X j ^ a) := by
      rw [map_sub]
      ring
    _ = _ := by rw [pow_pair_sub_eq_geometric _ _ a b hba]; ring

end CBetaE

end
