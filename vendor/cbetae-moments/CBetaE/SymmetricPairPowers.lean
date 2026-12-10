/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AbsoluteVandermonde
public import CBetaE.BranchingParameterComparison

/-! # Collecting signed powers of symmetric pair gaps -/

@[expose] public section

open Finset

namespace CBetaE

/-- Each off-diagonal gap occurs once with each endpoint's exponent. -/
theorem symmetric_pair_power_product {n : ℕ} (g : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hsym : ∀ i j, g i j = g j i) (hpos : ∀ i j, i ≠ j → 0 < g i j) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (g i j) ^ (p i)) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then (g i j) ^ (p i + p j) else 1 := by
  classical
  have hrow (i : Fin n) : (∏ j ∈ Finset.univ.erase i, (g i j) ^ (p i)) =
      ∏ j : Fin n, if i = j then 1 else (g i j) ^ (p i) := by
    have he : Finset.univ.erase i = Finset.univ.filter (fun j => i ≠ j) := by
      ext j; simp [ne_comm]
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  have he (i j : Fin n) : (if i = j then (1 : ℝ) else (g i j) ^ (p i)) =
      (if i < j then (g i j) ^ (p i) else 1) * (if j < i then (g i j) ^ (p i) else 1) := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_one]
    · subst j; simp
    · simp only [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_left h, one_mul]
  have hlow : (∏ i : Fin n, ∏ j : Fin n, if j < i then (g i j) ^ (p i) else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then (g i j) ^ (p j) else 1 := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split_ifs
    · rw [hsym]
    · rfl
  simp_rw [hrow, he, Finset.prod_mul_distrib]
  rw [hlow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    exact (Real.rpow_add (hpos i j hij.ne) _ _).symm
  · simp only [ite_eq_right hij, one_mul]

/-- The Vandermonde Jacobian supplies one further power of every upper gap. -/
theorem absoluteVandermonde_mul_pair_powers {n : ℕ} (z a : Fin n → ℝ) (hz : Function.Injective z) :
    absoluteVandermonde z *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |z i - z j| ^ (a i - 1)) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then |z i - z j| ^ (a i + a j - 1) else 1 := by
  rw [symmetric_pair_power_product (fun i j => |z i - z j|) (fun i => a i - 1)
    (fun i j => abs_sub_comm _ _) (fun i j hij => abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hz h))))]
  unfold absoluteVandermonde
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    have hgap : 0 < |z i - z j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hij.ne (hz h)))
    calc
      _ = |z i - z j| ^ (1 : ℝ) * |z i - z j| ^ (a i - 1 + (a j - 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hgap]; congr 1; ring
  · simp only [ite_eq_right hij, one_mul]

end CBetaE

end
