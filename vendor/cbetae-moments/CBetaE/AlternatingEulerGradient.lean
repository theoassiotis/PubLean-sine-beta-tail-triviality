/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularVandermondeGradient

/-! # Alternating staircase Euler weights and the Vandermonde gradient -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem jackEuler_finsetSum {n : ℕ} {I : Type*} (s : Finset I)
    (f : I → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    jackEuler i (∑ a ∈ s, f a) = ∑ a ∈ s, jackEuler i (f a) := by
  unfold jackEuler
  rw [map_sum, mul_sum]

theorem jackEuler_polynomialAlternation {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    jackEuler i (polynomialAlternation p) =
      ∑ e : Equiv.Perm (Fin n), permutationSignPolynomial e *
        MvPolynomial.rename e (jackEuler (e.symm i) p) := by
  rw [polynomialAlternation, jackEuler_finsetSum]
  apply sum_congr rfl
  intro e _
  rw [permutationSignPolynomial, jackEuler_C_mul,
    ← jackEuler_rename e (e.symm i) p, Equiv.apply_symm_apply]

theorem jackEuler_staircase {n : ℕ} (i : Fin n) :
    jackEuler i (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ (n - 1 - j.val)) =
      MvPolynomial.C ((n - 1 - i.val : ℕ) : ℝ) *
        ∏ j : Fin n, MvPolynomial.X j ^ (n - 1 - j.val) := by
  rw [MvPolynomial.prod_X_pow, jackEuler_monomial]
  simp only [Finsupp.indicator_apply, mem_univ, dite_true]

theorem polynomialAlternation_staircase_Euler {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) :
    polynomialAlternation
        ((∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ (n - 1 - j.val)) *
          ∑ i : Fin n, MvPolynomial.C ((n - 1 - i.val : ℕ) : ℝ) * jackEuler i p) =
      ∑ i : Fin n, jackEuler i (circularVandermonde n) * jackEuler i p := by
  let m : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ (n - 1 - j.val)
  have hm : polynomialAlternation m = circularVandermonde n := by
    simpa only [MvPolynomial.C_0, add_zero] using polynomialAlternation_staircase (n := n) 0
  rw [← hm]
  simp_rw [jackEuler_polynomialAlternation]
  simp only [sum_mul]
  rw [sum_comm]
  unfold polynomialAlternation
  simp only [map_mul, map_sum, MvPolynomial.rename_C, mul_sum]
  apply sum_congr rfl
  intro e _
  apply Fintype.sum_equiv e
  intro j
  rw [Equiv.symm_apply_apply]
  have hEm : jackEuler j m = MvPolynomial.C ((n - 1 - j.val : ℕ) : ℝ) * m := jackEuler_staircase j
  rw [hEm, map_mul, MvPolynomial.rename_C, ← jackEuler_rename e j p, hp e]
  ring

end CBetaE

end
