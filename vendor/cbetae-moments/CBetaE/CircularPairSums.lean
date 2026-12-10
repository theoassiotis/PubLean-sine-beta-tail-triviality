/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DifferentialSekiguchiEigenfunction

/-! # Exact pair-sum multiplicities for the circular differential operator -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_circularPairs {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin n × Fin n → R) :
    (∑ ij ∈ circularPairs n, f ij) = ∑ i : Fin n, ∑ j : Fin n, if i < j then f (i, j) else 0 := by
  simp only [circularPairs, sum_filter, Fintype.sum_prod_type]

theorem sum_circularPairs_add {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → R) :
    (∑ ij ∈ circularPairs n, (f ij.1 + f ij.2)) = ((n - 1 : ℕ) : R) * ∑ i, f i := by
  rw [sum_circularPairs]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i + f j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i else 0) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then f j else 0 := by
    simp only [ite_add_zero, sum_add_distrib]
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if i < j then f j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f i else 0 := by rw [sum_comm]
  rw [hswap, ← sum_add_distrib]
  have hcombine (i : Fin n) : (∑ j : Fin n, if i < j then f i else 0) +
      (∑ j : Fin n, if j < i then f i else 0) = ((n - 1 : ℕ) : R) * f i := by
    rw [← sum_add_distrib]
    have he (j : Fin n) : (if i < j then f i else 0) + (if j < i then f i else 0) =
        if j ≠ i then f i else 0 := by
      rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
    simp_rw [he]
    rw [← sum_filter]
    have hs : (univ.filter fun j : Fin n => j ≠ i) = univ.erase i := by ext j; simp
    rw [hs, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  simp_rw [hcombine]
  rw [mul_sum]

end CBetaE

end
