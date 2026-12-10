/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonGoodKernel

/-! # Good's lowering recursion for positive integer exponents -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

def dysonLowerExponent {n : ℕ} (a : Fin n → ℕ) (k : Fin n) : Fin n → ℕ :=
  Function.update a k (a k - 1)

theorem dysonAngularIntegrand_lower_factor {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (k : Fin n) (theta : Fin n → Angle) :
    dysonAngularIntegrand (dysonLowerExponent a k) theta =
      (∏ i, dysonAngularRow theta i ^ (a i - 1)) *
        ∏ i ∈ univ.erase k, dysonAngularRow theta i := by
  have he (i : Fin n) : dysonAngularRow theta i ^ (dysonLowerExponent a k i) =
      dysonAngularRow theta i ^ (a i - 1) * (if i = k then 1 else dysonAngularRow theta i) := by
    by_cases hik : i = k
    · subst i
      simp only [dysonLowerExponent, Function.update_self, ite_true, mul_one]
    · simp only [dysonLowerExponent, Function.update_of_ne hik, hik, ite_false]
      rw [← pow_succ, Nat.sub_add_cancel (ha i)]
  unfold dysonAngularIntegrand
  simp_rw [he]
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_erase_mul univ (fun i => if i = k then 1 else dysonAngularRow theta i) (mem_univ k)]
  simp only [ite_true, mul_one]
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem dysonAngularIntegrand_good_recursion {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (theta : Fin n → Angle) :
    dysonAngularIntegrand a theta = ∑ k, dysonAngularIntegrand (dysonLowerExponent a k) theta := by
  have hf : dysonAngularIntegrand a theta =
      (∏ i, dysonAngularRow theta i ^ (a i - 1)) * ∏ i, dysonAngularRow theta i := by
    unfold dysonAngularIntegrand
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [← pow_succ, Nat.sub_add_cancel (ha i)]
  rw [hf, prod_dysonAngularRow_eq_sum_erase hn theta, mul_sum]
  apply sum_congr rfl
  intro k hk
  exact (dysonAngularIntegrand_lower_factor a ha k theta).symm

noncomputable def dysonConstantTerm {n : ℕ} (a : Fin n → ℕ) : ℂ :=
  ∫ theta, dysonAngularIntegrand a theta ∂torusMeasure n

theorem dysonConstantTerm_good_recursion {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    dysonConstantTerm a = ∑ k, dysonConstantTerm (dysonLowerExponent a k) := by
  unfold dysonConstantTerm
  simp_rw [dysonAngularIntegrand_good_recursion hn a ha]
  exact integral_finsetSum univ (fun k _ => integrable_dysonAngularIntegrand _)

theorem sum_dysonLowerExponent {n : ℕ} (a : Fin n → ℕ) (k : Fin n) (hk : 0 < a k) :
    (∑ i, dysonLowerExponent a k i) = (∑ i, a i) - 1 := by
  unfold dysonLowerExponent
  rw [sum_update_of_mem (mem_univ k), ← sum_erase_add _ _ (mem_univ k)]
  simp only [sdiff_singleton_eq_erase]
  omega

end CBetaE

end
