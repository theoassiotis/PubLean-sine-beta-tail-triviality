/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonGoodRecursion

/-! # The one-sided Fourier boundary condition in Good's proof -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem integral_polynomial_star_unitPoint (P : Polynomial ℂ) :
    (∫ t, P.eval (star (unitPoint t)) ∂angleMeasure) = P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, Polynomial.coeff_add]
    have hiP : Integrable (fun t : Angle => P.eval (star (unitPoint t))) angleMeasure :=
      (P.continuous.comp continuous_unitPoint.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiQ : Integrable (fun t : Angle => Q.eval (star (unitPoint t))) angleMeasure :=
      (Q.continuous.comp continuous_unitPoint.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hiP hiQ, hP, hQ]
  | monomial m c =>
    simp only [Polynomial.eval_monomial, Polynomial.coeff_monomial]
    rw [integral_const_mul]
    have hf (t : Angle) : star (unitPoint t) ^ m = fourier (-(m : ℤ)) t := by
      rw [← star_pow, unitPoint_pow, fourier_neg]
      rfl
    simp_rw [hf]
    rw [integral_fourier_mode]
    by_cases hm : m = 0
    · subst m; simp
    · simp [hm]

theorem integral_dyson_boundary_factors {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (a : ι → ℕ) :
    (∫ t, (∏ j ∈ s, (1 - z j * star (unitPoint t)) ^ a j) ∂angleMeasure) = 1 := by
  let P : Polynomial ℂ := ∏ j ∈ s, (1 - Polynomial.C (z j) * Polynomial.X) ^ a j
  have h := integral_polynomial_star_unitPoint P
  have h0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, sub_zero, one_pow, prod_const_one]
  rw [h0] at h
  simpa only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, sub_zero, one_pow, prod_const_one] using h

theorem dysonAngularRow_insertNth {n : ℕ} (i : Fin (n + 1))
    (t : Angle) (theta : Fin n → Angle) (j : Fin n) :
    dysonAngularRow (i.insertNth t theta) (i.succAbove j) =
      (1 - unitPoint (theta j) * star (unitPoint t)) * dysonAngularRow theta j := by
  let z : Fin (n + 1) → Angle := i.insertNth t theta
  change dysonAngularRow z (i.succAbove j) = _
  have hrow : dysonAngularRow z (i.succAbove j) =
      ∏ k : Fin (n + 1), if k = i.succAbove j then 1 else
        (1 - unitPoint (z (i.succAbove j)) * star (unitPoint (z k))) := by
    unfold dysonAngularRow
    symm
    rw [← prod_erase_mul univ _ (mem_univ (i.succAbove j))]
    simp only [ite_true, mul_one]
    apply prod_congr rfl
    intro k hk
    rw [ite_eq_right (mem_erase.mp hk).1]
  rw [hrow, Fin.prod_univ_succAbove _ i]
  simp only [z, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
    ite_eq_right (Ne.symm (Fin.succAbove_ne i j))]
  congr 1
  unfold dysonAngularRow
  rw [← prod_erase_mul univ
    (fun k => if i.succAbove k = i.succAbove j then 1 else
      1 - unitPoint (theta j) * star (unitPoint (theta k))) (mem_univ j)]
  simp only [ite_true, mul_one]
  apply prod_congr rfl
  intro k hk
  rw [ite_eq_right (fun he => (mem_erase.mp hk).1 (Fin.succAbove_right_injective he))]

theorem dysonAngularIntegrand_insertNth_zero {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → ℕ) (hai : a i = 0) (t : Angle) (theta : Fin n → Angle) :
    dysonAngularIntegrand a (i.insertNth t theta) =
      dysonAngularIntegrand (fun j => a (i.succAbove j)) theta *
        ∏ j : Fin n, (1 - unitPoint (theta j) * star (unitPoint t)) ^ a (i.succAbove j) := by
  unfold dysonAngularIntegrand
  rw [Fin.prod_univ_succAbove _ i, hai, pow_zero, one_mul]
  simp_rw [dysonAngularRow_insertNth, mul_pow]
  rw [prod_mul_distrib, mul_comm]

theorem integral_dysonAngularIntegrand_insertNth_zero {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → ℕ) (hai : a i = 0) (theta : Fin n → Angle) :
    (∫ t, dysonAngularIntegrand a (i.insertNth t theta) ∂angleMeasure) =
      dysonAngularIntegrand (fun j => a (i.succAbove j)) theta := by
  simp_rw [dysonAngularIntegrand_insertNth_zero i a hai]
  rw [integral_const_mul, integral_dyson_boundary_factors, mul_one]

theorem dysonConstantTerm_zero_coordinate {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → ℕ) (hai : a i = 0) :
    dysonConstantTerm a = dysonConstantTerm (fun j => a (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Angle) i
  have hp : MeasurePreserving e (torusMeasure (n + 1)) (angleMeasure.prod (torusMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ => angleMeasure) i
  have hi := hp.symm.integrable_comp_of_integrable (integrable_dysonAngularIntegrand a)
  unfold dysonConstantTerm
  rw [← hp.symm.integral_comp' (dysonAngularIntegrand a)]
  rw [integral_prod_symm (fun p => dysonAngularIntegrand a (e.symm p)) hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (integral_dysonAngularIntegrand_insertNth_zero i a hai)

end CBetaE

end
