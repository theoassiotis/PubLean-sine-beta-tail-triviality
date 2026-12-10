/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BetaPowerMoments
public import CBetaE.GammaMultiplicationRatio
public import CBetaE.CircularDensityVandermonde

/-! # The bounded beta-product comparison distribution -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace CBetaE

noncomputable def dysonBetaShape (n : ℕ) (j : Fin n) : ℝ := (j.val + 1 : ℝ) / (n + 1 : ℝ)

theorem dysonBetaShape_pos (n : ℕ) (j : Fin n) : 0 < dysonBetaShape n j := by
  unfold dysonBetaShape
  positivity

theorem dysonBetaShape_lt_one (n : ℕ) (j : Fin n) : dysonBetaShape n j < 1 := by
  unfold dysonBetaShape
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast Nat.add_lt_add_right j.isLt 1

noncomputable def dysonBetaFactor (n : ℕ) (j : Fin n) : Measure ℝ :=
  betaMeasure (dysonBetaShape n j) (1 - dysonBetaShape n j)

instance dysonBetaFactor_probability (n : ℕ) (j : Fin n) : IsProbabilityMeasure (dysonBetaFactor n j) :=
  isProbabilityMeasureBeta (dysonBetaShape_pos n j) (sub_pos.mpr (dysonBetaShape_lt_one n j))

noncomputable def dysonBetaProductMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (dysonBetaFactor n)

instance dysonBetaProductMeasure_probability (n : ℕ) : IsProbabilityMeasure (dysonBetaProductMeasure n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (dysonBetaFactor n)))

noncomputable def dysonBetaProduct (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n + 1 : ℝ) ^ (n + 1) * ∏ j, x j

theorem continuous_dysonBetaProduct (n : ℕ) : Continuous (dysonBetaProduct n) := by
  unfold dysonBetaProduct
  exact (continuous_finsetProd univ (fun j _ => continuous_apply j)).const_mul _

theorem ae_dysonBetaProduct_coordinates_unit (n : ℕ) :
    ∀ᵐ x ∂dysonBetaProductMeasure n, ∀ j, x j ∈ Icc (0 : ℝ) 1 := by
  apply Filter.eventually_all.mpr
  intro j
  exact (Measure.tendsto_eval_ae_ae (i := j) (μ := dysonBetaFactor n)).eventually
    (ae_betaMeasure_mem_unit (dysonBetaShape_pos n j) (sub_pos.mpr (dysonBetaShape_lt_one n j)))

theorem ae_dysonBetaProduct_mem_Icc (n : ℕ) :
    ∀ᵐ x ∂dysonBetaProductMeasure n, dysonBetaProduct n x ∈ Icc (0 : ℝ) ((n + 1 : ℝ) ^ (n + 1)) := by
  filter_upwards [ae_dysonBetaProduct_coordinates_unit n] with x hx
  constructor
  · exact mul_nonneg (by positivity) (prod_nonneg (fun j _ => (hx j).1))
  · have hp : (∏ j, x j) ≤ 1 := prod_le_one₀ (fun j _ => (hx j).1) (fun j _ => (hx j).2)
    exact mul_le_of_le_one_right (by positivity) hp

theorem integral_dysonBetaProduct_rpow_product (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, dysonBetaProduct n x ^ r ∂dysonBetaProductMeasure n) =
      ((n + 1 : ℝ) ^ (n + 1)) ^ r *
        ∏ j : Fin n, Real.Gamma (dysonBetaShape n j + r) /
          (Real.Gamma (dysonBetaShape n j) * Real.Gamma (1 + r)) := by
  have he : (fun x => dysonBetaProduct n x ^ r) =ᵐ[dysonBetaProductMeasure n]
      fun x => ((n + 1 : ℝ) ^ (n + 1)) ^ r * ∏ j, (x j) ^ r := by
    filter_upwards [ae_dysonBetaProduct_coordinates_unit n] with x hx
    unfold dysonBetaProduct
    rw [Real.mul_rpow (by positivity) (prod_nonneg (fun j _ => (hx j).1)),
      real_rpow_finsetProd univ x (fun j _ => (hx j).1)]
  rw [integral_congr_ae he, integral_const_mul]
  unfold dysonBetaProductMeasure
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (x : ℝ) => x ^ r)]
  congr 1
  apply prod_congr rfl
  intro j hj
  unfold dysonBetaFactor
  rw [integral_betaMeasure_rpow (dysonBetaShape_pos n j)
    (sub_pos.mpr (dysonBetaShape_lt_one n j)) hr,
    show dysonBetaShape n j + (1 - dysonBetaShape n j) = 1 by ring,
    Real.Gamma_one, mul_one]

end CBetaE

end
