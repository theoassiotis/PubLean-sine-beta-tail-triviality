/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonIntegerMoments
public import CBetaE.DysonBetaMoments
public import CBetaE.BoundedMomentUniqueness

/-! # Dyson's circular integral for every positive real parameter -/

@[expose] public section

open Finset MeasureTheory Set
open scoped Classical

namespace CBetaE

theorem dysonVandermondeSquare_le {n : ℕ} (theta : Fin n → Angle) :
    dysonVandermondeSquare theta ≤ (4 : ℝ) ^ (circularPairs n).card := by
  unfold dysonVandermondeSquare
  calc
    _ ≤ ∏ ij ∈ circularPairs n, (4 : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
      intro ij hij
      have hn : ‖unitPoint (theta ij.1) - unitPoint (theta ij.2)‖ ≤ 2 := by
        calc
          _ ≤ ‖unitPoint (theta ij.1)‖ + ‖unitPoint (theta ij.2)‖ := norm_sub_le _ _
          _ = 2 := by simp only [norm_unitPoint]; norm_num
      nlinarith [norm_nonneg (unitPoint (theta ij.1) - unitPoint (theta ij.2))]
    _ = _ := prod_const _

theorem integral_dysonVandermondeSquare_rpow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ theta : Fin n → Angle, dysonVandermondeSquare theta ^ r ∂torusMeasure n) =
      Real.Gamma ((n : ℝ) * r + 1) / Real.Gamma (r + 1) ^ n := by
  cases n with
  | zero =>
    have hz (theta : Fin 0 → Angle) : dysonVandermondeSquare theta = 1 := by
      apply prod_eq_one
      intro ij hij
      exact Fin.elim0 ij.1
    simp_rw [hz]
    simp only [Real.one_rpow, Nat.cast_zero, zero_mul, zero_add, Real.Gamma_one, pow_zero, div_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  | succ n =>
    let B : ℝ := max ((4 : ℝ) ^ (circularPairs (n + 1)).card) ((n + 1 : ℝ) ^ (n + 1))
    have hx : ∀ᵐ theta ∂torusMeasure (n + 1), dysonVandermondeSquare theta ∈ Icc (0 : ℝ) B :=
      Filter.Eventually.of_forall (fun theta => ⟨dysonVandermondeSquare_nonneg theta,
        (dysonVandermondeSquare_le theta).trans (le_max_left _ _)⟩)
    have hy : ∀ᵐ x ∂dysonBetaProductMeasure n, dysonBetaProduct n x ∈ Icc (0 : ℝ) B :=
      (ae_dysonBetaProduct_mem_Icc n).mono (fun x hx => ⟨hx.1, hx.2.trans (le_max_right _ _)⟩)
    have hm (m : ℕ) : (∫ theta : Fin (n + 1) → Angle,
        dysonVandermondeSquare theta ^ m ∂torusMeasure (n + 1)) =
        ∫ x, dysonBetaProduct n x ^ m ∂dysonBetaProductMeasure n := by
      rw [integral_dysonVandermondeSquare_pow, integral_dysonBetaProduct_pow]
    have he := integral_continuous_eq_of_bounded_moments
      (continuous_dysonVandermondeSquare (n + 1)).measurable
      (continuous_dysonBetaProduct n).measurable 0 B hx hy hm
      (fun x : ℝ => x ^ r) (continuous_id.rpow_const (fun _ => Or.inr hr.le))
    rw [he, integral_dysonBetaProduct_rpow n hr.le]
    norm_cast

end CBetaE

end
