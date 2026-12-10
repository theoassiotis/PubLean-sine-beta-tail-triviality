/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularPairSums

/-! # The polynomial Vandermonde-gradient formula for the circular operator -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem jackEuler_mul {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    jackEuler i (p * q) = jackEuler i p * q + p * jackEuler i q := by
  unfold jackEuler
  rw [MvPolynomial.pderiv_mul]
  ring

theorem jackEuler_finsetProd {n : ℕ} {I : Type*} [DecidableEq I] (s : Finset I)
    (f : I → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    jackEuler i (∏ a ∈ s, f a) =
      ∑ a ∈ s, (∏ b ∈ s.erase a, f b) * jackEuler i (f a) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, jackEuler, MvPolynomial.pderiv_one, mul_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, jackEuler_mul, ih, sum_insert ha, erase_insert ha]
    have hs : (∑ b ∈ s, (∏ c ∈ (insert a s).erase b, f c) * jackEuler i (f b)) =
        f a * ∑ b ∈ s, (∏ c ∈ s.erase b, f c) * jackEuler i (f b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      have hab : a ≠ b := fun he => ha (he ▸ hb)
      rw [erase_insert_of_ne hab, prod_insert (notMem_mono (erase_subset _ _) ha)]
      ring
    rw [hs]
    ring

theorem sum_jackEuler_gap_mul {n : ℕ} (a b : Fin n) (f : Fin n → MvPolynomial (Fin n) ℝ) :
    (∑ i : Fin n, jackEuler i (MvPolynomial.X a - MvPolynomial.X b) * f i) =
      MvPolynomial.X a * f a - MvPolynomial.X b * f b := by
  simp [jackEuler, Pi.single_apply, mul_sub, sub_mul, mul_ite, ite_mul, sum_sub_distrib]

theorem sum_jackEuler_vandermonde_mul {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    (∑ i : Fin n, jackEuler i (circularVandermonde n) * f i) =
      ∑ ij ∈ circularPairs n,
        (∏ kl ∈ (circularPairs n).erase ij, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
          (MvPolynomial.X ij.1 * f ij.1 - MvPolynomial.X ij.2 * f ij.2) := by
  simp_rw [circularVandermonde, jackEuler_finsetProd, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ij _
  rw [← sum_jackEuler_gap_mul ij.1 ij.2 f, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- A denominator-free gradient identity, valid for every polynomial and
including collision points and the empty ranks. -/
theorem clearedCircularJackOperator_gradient {n : ℕ} (delta : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    clearedCircularJackOperator delta p =
      circularVandermonde n * (∑ i, jackEuler i (jackEuler i p)) +
        MvPolynomial.C delta *
          (2 * (∑ i, jackEuler i (circularVandermonde n) * jackEuler i p) -
            ((n - 1 : ℕ) : MvPolynomial (Fin n) ℝ) * circularVandermonde n * ∑ i, jackEuler i p) := by
  have hpair (ij : Fin n × Fin n) (hij : ij ∈ circularPairs n) :
      (∏ kl ∈ (circularPairs n).erase ij, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
          (MvPolynomial.X ij.1 + MvPolynomial.X ij.2) * (jackEuler ij.1 p - jackEuler ij.2 p) =
        2 * ((∏ kl ∈ (circularPairs n).erase ij, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
          (MvPolynomial.X ij.1 * jackEuler ij.1 p - MvPolynomial.X ij.2 * jackEuler ij.2 p)) -
          circularVandermonde n * (jackEuler ij.1 p + jackEuler ij.2 p) := by
    have hv : circularVandermonde n =
        (∏ kl ∈ (circularPairs n).erase ij, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
          (MvPolynomial.X ij.1 - MvPolynomial.X ij.2) :=
      (prod_erase_mul (circularPairs n) _ hij).symm
    rw [hv]
    ring
  unfold clearedCircularJackOperator
  rw [sum_congr rfl hpair, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← sum_jackEuler_vandermonde_mul (fun i => jackEuler i p), sum_circularPairs_add n (fun i => jackEuler i p)]
  ring

end CBetaE

end
