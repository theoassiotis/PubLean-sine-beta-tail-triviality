/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import CBetaE.InterlacingResidues

/-! # Absolute Vandermonde products for the residue Jacobian -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def absoluteVandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then |x i - x j| else 1

theorem absoluteVandermonde_pos {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    0 < absoluteVandermonde x := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => (ne_of_lt hij) (hx h)))
  · exact zero_lt_one

theorem abs_det_vandermonde {n : ℕ} (x : Fin n → ℝ) :
    |(Matrix.vandermonde x).det| = absoluteVandermonde x := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ j ∈ Finset.Ioi i, |x j - x i|) = ∏ j, if i < j then |x i - x j| else 1
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  apply Finset.prod_congr rfl
  intro j _
  exact abs_sub_comm _ _

theorem prod_abs_differences_erase_eq_ite {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, |x i - x j|) =
      ∏ j : Fin n, if i = j then 1 else |x i - x j| := by
  classical
  have he : Finset.univ.erase i = (Finset.univ.filter fun j => ¬ i = j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
    exact ne_comm
  rw [he, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i = j <;> simp only [hij, not_true_eq_false, not_false_eq_true, ite_true, ite_false]

/-- The product of all absolute nodal derivatives is the squared Vandermonde. -/
theorem prod_abs_differences_erase {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |x i - x j|) = (absoluteVandermonde x) ^ 2 := by
  classical
  have he (i j : Fin n) : (if i = j then (1 : ℝ) else |x i - x j|) =
      (if i < j then |x i - x j| else 1) * (if j < i then |x i - x j| else 1) := by
    rcases lt_trichotomy i j with hij | heq | hji
    · simp only [ite_eq_right hij.ne, ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le), mul_one]
    · subst j; simp
    · simp only [ite_eq_right hji.ne', ite_eq_right (not_lt.mpr hji.le), ite_eq_left hji, one_mul]
  have hlow : (∏ i : Fin n, ∏ j : Fin n, if j < i then |x i - x j| else 1) = absoluteVandermonde x := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split_ifs
    · exact abs_sub_comm _ _
    · rfl
  simp_rw [prod_abs_differences_erase_eq_ite, he]
  simp_rw [Finset.prod_mul_distrib]
  rw [hlow]
  change absoluteVandermonde x * absoluteVandermonde x = _
  ring

/-- Separate the last upper coordinate from its preceding Vandermonde. -/
theorem absoluteVandermonde_snoc {n : ℕ} (x : Fin (n + 1) → ℝ) :
    absoluteVandermonde x = absoluteVandermonde (fun i : Fin n => x i.castSucc) *
      ∏ i : Fin n, |x i.castSucc - x (Fin.last n)| := by
  classical
  unfold absoluteVandermonde
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1), if Fin.last n < j then |x (Fin.last n) - x j| else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [ite_eq_right (not_lt.mpr (Fin.le_last j))]
  rw [hlast, mul_one]
  have he (i : Fin n) :
      (∏ j : Fin (n + 1), if i.castSucc < j then |x i.castSucc - x j| else 1) =
      (∏ j : Fin n, if i < j then |x i.castSucc - x j.castSucc| else 1) *
        |x i.castSucc - x (Fin.last n)| := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]

/-- Deleting the last residue leaves the product of the full and truncated
absolute Vandermonde normalisers. -/
theorem prod_abs_upper_denominator_head {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i.castSucc, |x i.castSucc - x j|) =
      absoluteVandermonde (fun i : Fin n => x i.castSucc) * absoluteVandermonde x := by
  classical
  have he (i : Fin n) : (∏ j ∈ Finset.univ.erase i.castSucc, |x i.castSucc - x j|) =
      (∏ j : Fin n, if i = j then 1 else |x i.castSucc - x j.castSucc|) *
        |x i.castSucc - x (Fin.last n)| := by
    rw [prod_abs_differences_erase_eq_ite, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ite_false]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  have hh : (∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else |x i.castSucc - x j.castSucc|) =
      (absoluteVandermonde (fun i : Fin n => x i.castSucc)) ^ 2 := by
    simp_rw [← prod_abs_differences_erase_eq_ite (fun i : Fin n => x i.castSucc)]
    exact prod_abs_differences_erase _
  rw [hh, absoluteVandermonde_snoc x]
  ring

end CBetaE

end
