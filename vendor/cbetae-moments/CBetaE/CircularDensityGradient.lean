/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensitySlices
public import CBetaE.CircleChordTorusDerivatives

/-! # The measurable angular density gradient and uniform section bounds -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

noncomputable def cbetaDensityGradient {n : ℕ} (delta : ℝ)
    (i : Fin n) (theta : Fin n → Angle) : ℝ :=
  cbetaDensitySliceConstant (2 * delta) theta i *
    circleChordTorusProductDerivative (univ.erase i) delta theta (theta i)

theorem continuous_cbetaDensitySliceConstant {n : ℕ} {beta : ℝ} (hb : 0 < beta) (i : Fin n) :
    Continuous (fun theta : Fin n → Angle => cbetaDensitySliceConstant beta theta i) := by
  unfold cbetaDensitySliceConstant
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro p hp
  exact (((continuous_unitPoint.comp (continuous_apply p.1)).sub
    (continuous_unitPoint.comp (continuous_apply p.2))).norm).rpow_const (fun _ => Or.inr hb.le)

theorem measurable_cbetaDensityGradient {n : ℕ} {delta : ℝ} (hd : 0 < delta) (i : Fin n) :
    Measurable (cbetaDensityGradient delta i) := by
  have hu : Measurable unitPoint := continuous_unitPoint.measurable
  have hc := (continuous_cbetaDensitySliceConstant (by positivity : 0 < 2 * delta) i).measurable
  unfold cbetaDensityGradient circleChordTorusProductDerivative circleChordTorusDerivative
  fun_prop

theorem cbetaDensitySliceConstant_update {n : ℕ} (beta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : Angle) :
    cbetaDensitySliceConstant beta (Function.update theta i t) i =
      cbetaDensitySliceConstant beta theta i := by
  unfold cbetaDensitySliceConstant
  congr 1
  apply prod_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [Function.update_of_ne (fun he => h (Or.inl he)),
    Function.update_of_ne (fun he => h (Or.inr he))]

theorem circleChordTorusProductDerivative_update {n : ℕ} (delta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t u : Angle) :
    circleChordTorusProductDerivative (univ.erase i) delta (Function.update theta i t) u =
      circleChordTorusProductDerivative (univ.erase i) delta theta u := by
  unfold circleChordTorusProductDerivative
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp (mem_erase.mp hk).2).1]

theorem cbetaDensityGradient_update {n : ℕ} (delta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : Angle) :
    cbetaDensityGradient delta i (Function.update theta i t) =
      cbetaDensitySliceConstant (2 * delta) theta i *
        circleChordTorusProductDerivative (univ.erase i) delta theta t := by
  unfold cbetaDensityGradient
  rw [cbetaDensitySliceConstant_update, Function.update_self,
    circleChordTorusProductDerivative_update]

theorem cbetaDensityGradient_update_coe {n : ℕ} (delta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : ℝ) :
    cbetaDensityGradient delta i (Function.update theta i (t : Angle)) =
      cbetaDensityAngularDerivative delta theta i t := by
  rw [cbetaDensityGradient_update]
  rfl

theorem integrable_cbetaDensityGradient_section {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) :
    Integrable (fun t => cbetaDensityGradient delta i (Function.update theta i t)) angleMeasure := by
  simp_rw [cbetaDensityGradient_update]
  exact (integrable_circleChordTorusProductDerivative (univ.erase i) hd theta).const_mul _

theorem norm_cbetaDensitySliceConstant_le {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) :
    ‖cbetaDensitySliceConstant (2 * delta) theta i‖ ≤
      ‖cbetaNormalization n (2 * delta)‖ * (2 ^ (2 * delta)) ^
        ((circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i))).card := by
  unfold cbetaDensitySliceConstant
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ p ∈ (circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)),
        (2 : ℝ) ^ (2 * delta) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (theta p.1)
      rw [← ht]
      exact norm_circleChordWeight_le hd (theta p.2) t
    _ = _ := prod_const _

noncomputable def cbetaDensityGradientBound (n : ℕ) (delta : ℝ) (i : Fin n) : ℝ :=
  (‖cbetaNormalization n (2 * delta)‖ * (2 ^ (2 * delta)) ^
    ((circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i))).card) *
      ∑ j ∈ univ.erase i, (2 ^ (2 * delta)) ^ ((univ.erase i).erase j).card *
        (2 * 2 ^ (2 * delta))

theorem integral_norm_cbetaDensityGradient_section_le {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) :
    (∫ t, ‖cbetaDensityGradient delta i (Function.update theta i t)‖ ∂angleMeasure) ≤
      cbetaDensityGradientBound n delta i := by
  simp_rw [cbetaDensityGradient_update, norm_mul]
  rw [integral_const_mul]
  apply mul_le_mul (norm_cbetaDensitySliceConstant_le hd theta i)
    (integral_norm_circleChordTorusProductDerivative_le (univ.erase i) hd theta)
    (integral_nonneg (fun _ => norm_nonneg _))
  positivity

end CBetaE

end
