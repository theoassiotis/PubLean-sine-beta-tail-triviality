/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonIntegerConstantTerm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # All integer moments of the squared circular Vandermonde -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

noncomputable def dysonVandermondeSquare {n : ℕ} (theta : Fin n → Angle) : ℝ :=
  ∏ ij ∈ circularPairs n, ‖unitPoint (theta ij.1) - unitPoint (theta ij.2)‖ ^ 2

theorem continuous_dysonVandermondeSquare (n : ℕ) :
    Continuous (dysonVandermondeSquare (n := n)) := by
  unfold dysonVandermondeSquare
  apply continuous_finsetProd
  intro ij hij
  exact (((continuous_unitPoint.comp (continuous_apply ij.1)).sub
    (continuous_unitPoint.comp (continuous_apply ij.2))).norm).pow 2

theorem dysonVandermondeSquare_nonneg {n : ℕ} (theta : Fin n → Angle) :
    0 ≤ dysonVandermondeSquare theta := prod_nonneg (fun _ _ => sq_nonneg _)

theorem circle_dyson_pair (s t : Angle) :
    (1 - unitPoint s * star (unitPoint t)) * (1 - unitPoint t * star (unitPoint s)) =
      ((‖unitPoint s - unitPoint t‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sub, Complex.star_def]
  have hs := unitPoint_mul_star_self s
  simp only [Complex.star_def] at hs
  linear_combination (unitPoint t * starRingEnd ℂ (unitPoint t) - 1) * hs

theorem prod_dysonAngularRow_eq_vandermondeSquare {n : ℕ} (theta : Fin n → Angle) :
    (∏ i, dysonAngularRow theta i) = (dysonVandermondeSquare theta : ℂ) := by
  have hprod : (∏ i : Fin n, ∏ j ∈ univ.erase i, (1 - unitPoint (theta i) * star (unitPoint (theta j)))) =
      ∏ ij ∈ circularPairs n,
        (1 - unitPoint (theta ij.1) * star (unitPoint (theta ij.2))) *
          (1 - unitPoint (theta ij.2) * star (unitPoint (theta ij.1))) := by
    have h := @sum_offDiagonal_eq_circularPairs (Additive ℂ) _ n
      (fun i j => Additive.ofMul (1 - unitPoint (theta i) * star (unitPoint (theta j))))
    exact congrArg Additive.toMul h
  unfold dysonAngularRow
  rw [hprod]
  simp only [dysonVandermondeSquare, Complex.ofReal_prod, circle_dyson_pair]

theorem dysonAngularIntegrand_constant {n : ℕ} (m : ℕ) (theta : Fin n → Angle) :
    dysonAngularIntegrand (fun _ : Fin n => m) theta = ((dysonVandermondeSquare theta ^ m : ℝ) : ℂ) := by
  unfold dysonAngularIntegrand
  rw [prod_pow, prod_dysonAngularRow_eq_vandermondeSquare, Complex.ofReal_pow]

theorem integral_dysonVandermondeSquare_pow (n m : ℕ) :
    (∫ theta : Fin n → Angle, dysonVandermondeSquare theta ^ m ∂torusMeasure n) =
      ((n * m).factorial : ℝ) / ((m.factorial : ℝ) ^ n) := by
  have h := dysonConstantTerm_eq_factorialRatio n (fun _ => m)
  unfold dysonConstantTerm dysonFactorialRatio at h
  simp only [dysonAngularIntegrand_constant, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, prod_const] at h
  rw [integral_complex_ofReal (f := fun theta : Fin n → Angle => dysonVandermondeSquare theta ^ m)] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

end CBetaE

end
