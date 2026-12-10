/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonGoodRecursion

/-! # The factorial quotient obeys Good's recursion and boundary values -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def dysonFactorialRatio {n : ℕ} (a : Fin n → ℕ) : ℂ :=
  ((∑ i, a i).factorial : ℂ) / ∏ i, ((a i).factorial : ℂ)

theorem dysonFactorialRatio_zero_coordinate {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → ℕ) (hai : a i = 0) :
    dysonFactorialRatio a = dysonFactorialRatio (fun j => a (i.succAbove j)) := by
  unfold dysonFactorialRatio
  rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i, hai, zero_add,
    Nat.factorial_zero, Nat.cast_one, one_mul]

theorem dysonFactorialRatio_lower {n : ℕ} (a : Fin n → ℕ) (k : Fin n) (hk : 0 < a k) :
    dysonFactorialRatio (dysonLowerExponent a k) =
      (a k : ℂ) * (((∑ i, a i) - 1).factorial : ℂ) / ∏ i, ((a i).factorial : ℂ) := by
  have hfac : (a k : ℂ) * ((a k - 1).factorial : ℂ) = ((a k).factorial : ℂ) := by
    have h := Nat.factorial_succ (a k - 1)
    rw [Nat.sub_add_cancel hk] at h
    exact_mod_cast h.symm
  have hprod : (a k : ℂ) * (∏ i, ((dysonLowerExponent a k i).factorial : ℂ)) =
      ∏ i, ((a i).factorial : ℂ) := by
    rw [← prod_erase_mul univ (fun i => ((dysonLowerExponent a k i).factorial : ℂ)) (mem_univ k),
      ← prod_erase_mul univ (fun i => ((a i).factorial : ℂ)) (mem_univ k)]
    simp only [dysonLowerExponent, Function.update_self]
    have he : (∏ i ∈ univ.erase k, ((Function.update a k (a k - 1) i).factorial : ℂ)) =
        ∏ i ∈ univ.erase k, ((a i).factorial : ℂ) := by
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [he]
    linear_combination (∏ i ∈ univ.erase k, ((a i).factorial : ℂ)) * hfac
  have hden : (∏ i, ((dysonLowerExponent a k i).factorial : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hak : (a k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold dysonFactorialRatio
  rw [sum_dysonLowerExponent a k hk, ← hprod]
  field_simp

theorem dysonFactorialRatio_good_recursion {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    dysonFactorialRatio a = ∑ k, dysonFactorialRatio (dysonLowerExponent a k) := by
  simp_rw [dysonFactorialRatio_lower a _ (ha _)]
  rw [← sum_div, ← sum_mul]
  have hS : 0 < ∑ i, a i := sum_pos' (fun i _ => (ha i).le) ⟨⟨0, hn⟩, mem_univ _, ha _⟩
  have hfac : ((∑ i, a i) : ℂ) * (((∑ i, a i) - 1).factorial : ℂ) = ((∑ i, a i).factorial : ℂ) := by
    have h := Nat.factorial_succ ((∑ i, a i) - 1)
    rw [Nat.sub_add_cancel hS] at h
    exact_mod_cast h.symm
  rw [hfac]
  rfl

end CBetaE

end
