/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSubsetKernelContinuity
public import Mathlib.Algebra.Polynomial.Roots

/-! # Every degree of the coupled rational subset kernel

Polynomial coefficient extraction turns the proved generating identity into
the rank-one branching recursion for each subset size.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

theorem subset_generating_coeff {R : Type*} [Semiring R] {m : ℕ}
    (a : Finset (Fin m) → R) (k : ℕ) :
    (∑ s : Finset (Fin m), Polynomial.C (a s) * Polynomial.X ^ s.card).coeff k =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, a s := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  simp only [eq_comm]

theorem pieri_subset_kernel_card {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (theta : ℝ) (r : ℕ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (r + 1),
      nodeSubsetWeight theta x s * ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j)) =
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
      nodeSubsetWeight (-theta) y s * ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j)) +
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      nodeSubsetWeight (-theta) y s * ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j)) := by
  let a : Finset (Fin (n + 1)) → ℝ := fun s =>
    nodeSubsetWeight theta x s * ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j)
  let b : Finset (Fin n) → ℝ := fun s =>
    nodeSubsetWeight (-theta) y s * ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j)
  let P : ℝ[X] := ∑ s : Finset (Fin (n + 1)), C (a s) * X ^ s.card
  let Q : ℝ[X] := ∑ s : Finset (Fin n), C (b s) * X ^ s.card
  have hp : P = (1 + X) * Q := by
    apply Polynomial.funext
    intro t
    have h := pieri_subset_kernel_generating x y theta t hx hy hxy
    have ha (s : Finset (Fin (n + 1))) : a s * t ^ s.card =
        t ^ s.card * nodeSubsetWeight theta x s *
          ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j) := by
      exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
    have hb (s : Finset (Fin n)) : b s * t ^ s.card =
        t ^ s.card * nodeSubsetWeight (-theta) y s *
          ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
      exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one, ha, hb] using h
  rw [add_mul, one_mul] at hp
  have hc := congrArg (fun p : ℝ[X] => p.coeff (r + 1)) hp
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul] at hc
  change (∑ s : Finset (Fin (n + 1)), C (a s) * X ^ s.card).coeff (r + 1) =
    (∑ s : Finset (Fin n), C (b s) * X ^ s.card).coeff (r + 1) +
      (∑ s : Finset (Fin n), C (b s) * X ^ s.card).coeff r at hc
  simpa only [subset_generating_coeff, a, b] using hc

end CBetaE

end
