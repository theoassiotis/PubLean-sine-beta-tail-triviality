/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Finite-product identities for the two continuous branching formulas -/

@[expose] public section

namespace CBetaE

theorem prod_ite_le_eq_prod_Ici {M : Type*} [CommMonoid M] {n : ℕ}
    (i : Fin n) (f : Fin n → M) :
    (∏ j, if i ≤ j then f j else 1) = ∏ j ∈ Finset.Ici i, f j := by
  rw [← Finset.prod_filter, Finset.filter_le_eq_Ici]

theorem rectangular_prod_eq_triangular {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin n → M) :
    (∏ i, ∏ j, f i j) = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then f i.castSucc j * f j.succ i else 1 := by
  simp_rw [prod_ite_le_eq_prod_Ici]
  exact Fin.prod_prod_eq_prod_triangle_mul f

theorem upper_pair_prod_eq_triangular {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ i, ∏ j, if i < j then f i j else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then f i.castSucc j.succ else 1 := by
  have h : (∏ i, ∏ j, if i < j then f i j else 1) =
      ∏ i : Fin (n + 1), ∏ j : Fin n, if i < j.succ then f i j.succ else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ]
    simp
  rw [h, rectangular_prod_eq_triangular]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i ≤ j
  · have h1 : i.castSucc < j.succ := by simpa using hij
    have h2 : ¬ j.succ < i.succ := by simpa using not_lt.mpr hij
    simp only [ite_eq_left hij, ite_eq_left h1, ite_eq_right h2, mul_one]
  · simp only [ite_eq_right hij]

/-- Split a diagonal normaliser from the strict lower-row differences and collect
all numerator and denominator factors. This is an algebraic identity. -/
theorem triangular_ratio_product {n : ℕ} (g : ℝ)
    (A B D E : Fin n → Fin n → ℝ) :
    (∏ i, ∏ j, if i ≤ j then (A i j / (if i = j then g else D i j)) * (B i j / E i j)
      else 1) =
    (∏ i, ∏ j, if i ≤ j then A i j * B i j else 1) /
      (g ^ n * ((∏ i, ∏ j, if i < j then D i j else 1) *
        (∏ i, ∏ j, if i ≤ j then E i j else 1))) := by
  let a (i j : Fin n) := if i ≤ j then A i j * B i j else 1
  let d (i j : Fin n) := if i < j then D i j else 1
  let e (i j : Fin n) := if i ≤ j then E i j else 1
  let z (i j : Fin n) := if i = j then g else 1
  have hpoint (i j : Fin n) :
      (if i ≤ j then (A i j / (if i = j then g else D i j)) * (B i j / E i j) else 1) =
      a i j / ((z i j * d i j) * e i j) := by
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        simp [a, d, e, z, div_mul_div_comm]
      · have hlt : i < j := lt_of_le_of_ne hij he
        simp only [a, d, e, z, ite_eq_left hij, ite_eq_right he, ite_eq_left hlt, one_mul]
        exact div_mul_div_comm _ _ _ _
    · have he : i ≠ j := by intro h; exact hij h.le
      have hlt : ¬ i < j := fun h => hij h.le
      simp [a, d, e, z, hij, he, hlt]
  simp_rw [hpoint, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hz : (∏ i, ∏ j, z i j) = g ^ n := by simp [z, Finset.prod_ite_eq]
  rw [hz]
  change (∏ i, ∏ j, a i j) / ((g ^ n * ∏ i, ∏ j, d i j) * ∏ i, ∏ j, e i j) = _
  rw [mul_assoc]

end CBetaE

end
