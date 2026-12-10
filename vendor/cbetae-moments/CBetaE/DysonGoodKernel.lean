/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularJackProjection
public import Mathlib.LinearAlgebra.Lagrange

/-! # Good's interpolation identity for the Dyson integrand -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def dysonAngularRow {n : ℕ} (theta : Fin n → Angle) (i : Fin n) : ℂ :=
  ∏ j ∈ univ.erase i, (1 - unitPoint (theta i) * star (unitPoint (theta j)))

noncomputable def dysonAngularIntegrand {n : ℕ} (a : Fin n → ℕ) (theta : Fin n → Angle) : ℂ :=
  ∏ i, dysonAngularRow theta i ^ a i

theorem continuous_dysonAngularIntegrand {n : ℕ} (a : Fin n → ℕ) :
    Continuous (dysonAngularIntegrand a) := by
  unfold dysonAngularIntegrand dysonAngularRow
  apply continuous_finsetProd
  intro i hi
  apply Continuous.pow
  apply continuous_finsetProd
  intro j hj
  exact continuous_const.sub ((continuous_unitPoint.comp (continuous_apply i)).mul
    (continuous_unitPoint.comp (continuous_apply j)).star)

theorem integrable_dysonAngularIntegrand {n : ℕ} (a : Fin n → ℕ) :
    MeasureTheory.Integrable (dysonAngularIntegrand a) (torusMeasure n) :=
  (continuous_dysonAngularIntegrand a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem unitPoint_mul_star_self (t : Angle) : unitPoint t * star (unitPoint t) = 1 := by
  simpa only [norm_unitPoint, one_pow, Complex.ofReal_one, Complex.star_def] using
    Complex.mul_conj' (unitPoint t)

theorem star_unitPoint_eq_inv (t : Angle) : star (unitPoint t) = (unitPoint t)⁻¹ := by
  exact (inv_eq_of_mul_eq_one_right (unitPoint_mul_star_self t)).symm

theorem sum_inv_dysonAngularRow {n : ℕ} (hn : 0 < n) (theta : Fin n → Angle)
    (htheta : Function.Injective theta) : (∑ i, (dysonAngularRow theta i)⁻¹) = 1 := by
  have hnodes : Function.Injective (fun i => unitPoint (theta i)) := unitPoint_injective.comp htheta
  have h := congrArg (Polynomial.eval (0 : ℂ))
    (Lagrange.sum_basis (s := univ) hnodes.injOn (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, Lagrange.basis,
    Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  unfold dysonAngularRow
  rw [← prod_inv_distrib]
  apply prod_congr rfl
  intro j hj
  have hzj : unitPoint (theta j) ≠ 0 := norm_pos_iff.mp (by rw [norm_unitPoint]; norm_num)
  rw [star_unitPoint_eq_inv]
  have hr : 1 - unitPoint (theta i) * (unitPoint (theta j))⁻¹ =
      -(unitPoint (theta i) - unitPoint (theta j)) / unitPoint (theta j) := by
    apply (eq_div_iff hzj).mpr
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hzj]
    ring
  rw [hr, inv_div, div_neg, div_eq_mul_inv]
  ring

theorem dysonAngularRow_eq_zero_of_collision {n : ℕ} (theta : Fin n → Angle)
    (i j : Fin n) (hij : i ≠ j) (he : theta i = theta j) : dysonAngularRow theta i = 0 := by
  unfold dysonAngularRow
  apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
  rw [he, unitPoint_mul_star_self, sub_self]

theorem prod_dysonAngularRow_eq_sum_erase {n : ℕ} (hn : 0 < n) (theta : Fin n → Angle) :
    (∏ i, dysonAngularRow theta i) = ∑ k, ∏ i ∈ univ.erase k, dysonAngularRow theta i := by
  by_cases htheta : Function.Injective theta
  · have hrow (i : Fin n) : dysonAngularRow theta i ≠ 0 := by
      unfold dysonAngularRow
      apply prod_ne_zero_iff.mpr
      intro j hj
      have hzj : unitPoint (theta j) ≠ 0 := norm_pos_iff.mp (by rw [norm_unitPoint]; norm_num)
      rw [star_unitPoint_eq_inv]
      intro hz
      have he : unitPoint (theta i) = unitPoint (theta j) := by
        have heq := sub_eq_zero.mp hz
        have hm := congrArg (fun z : ℂ => z * unitPoint (theta j)) heq
        simpa only [mul_assoc, inv_mul_cancel₀ hzj, mul_one, one_mul] using hm.symm
      exact (mem_erase.mp hj).1 (htheta (unitPoint_injective he)).symm
    calc
      _ = (∏ i, dysonAngularRow theta i) * ∑ k, (dysonAngularRow theta k)⁻¹ := by
        rw [sum_inv_dysonAngularRow hn theta htheta, mul_one]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [← prod_erase_mul univ (dysonAngularRow theta) hk, mul_assoc, mul_inv_cancel₀ (hrow k), mul_one]
  · simp only [Function.Injective] at htheta
    push Not at htheta
    obtain ⟨i, j, he, hij⟩ := htheta
    have hi := dysonAngularRow_eq_zero_of_collision theta i j hij he
    have hj := dysonAngularRow_eq_zero_of_collision theta j i (Ne.symm hij) he.symm
    rw [prod_eq_zero (mem_univ i) hi]
    symm
    apply sum_eq_zero
    intro k hk
    by_cases hki : k = i
    · subst k
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩) hj
    · exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hki, mem_univ i⟩) hi

end CBetaE

end
