/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BetaKernelIntegral
public import CBetaE.DirichletSimplex

/-! # Product Beta bounds away from the full endpoint corner -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

noncomputable def unitBetaKernel (delta : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (Set.Ioo 0 1).indicator (fun y => ENNReal.ofReal (y ^ (delta - 1) * (1 - y) ^ (delta - 1))) x

noncomputable def unitBetaProduct {n : ℕ} (delta : ℝ) (t : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, unitBetaKernel delta (t i)

theorem measurable_unitBetaKernel (delta : ℝ) : Measurable (unitBetaKernel delta) := by
  unfold unitBetaKernel
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem measurable_unitBetaProduct (n : ℕ) (delta : ℝ) : Measurable (@unitBetaProduct n delta) :=
  Finset.measurable_prod _ fun i _ => (measurable_unitBetaKernel delta).comp (measurable_pi_apply i)

theorem lintegral_unitBetaProduct (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    (∫⁻ t : Fin n → ℝ, unitBetaProduct delta t) =
      ENNReal.ofReal (Real.Gamma delta * Real.Gamma delta / Real.Gamma (delta + delta)) ^ n := by
  induction n with
  | zero => simp [unitBetaProduct, volume_pi]
  | succ n ih =>
    rw [lintegral_fin_cons _ (measurable_unitBetaProduct (n + 1) delta)]
    have he (a : ℝ) (t : Fin n → ℝ) : unitBetaProduct delta (Fin.cons a t) =
        unitBetaKernel delta a * unitBetaProduct delta t := by
      simp only [unitBetaProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [he, lintegral_const_mul _ (measurable_unitBetaProduct n delta)]
    rw [lintegral_mul_const _ (measurable_unitBetaKernel delta), ih]
    unfold unitBetaKernel
    rw [lintegral_indicator measurableSet_Ioo, lintegral_beta_kernel hd hd, pow_succ]
    exact mul_comm _ _

theorem lintegral_unitBetaProduct_lt_top (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    (∫⁻ t : Fin n → ℝ, unitBetaProduct delta t) < ⊤ := by
  rw [lintegral_unitBetaProduct n hd]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- Once a coordinate stays away from both endpoints, its singular factor is
uniformly bounded. All other endpoint singularities admit product Beta bounds. -/
theorem endpoint_power_le {delta eps x : ℝ} (hd : delta ≤ 1) (he : 0 < eps)
    (hx : eps ≤ x) (hx' : x ≤ 1 - eps) :
    x ^ (delta - 1) * (1 - x) ^ (delta - 1) ≤ (eps * eps) ^ (delta - 1) := by
  have hxp : 0 < x := he.trans_le hx
  have hxq : 0 < 1 - x := by linarith
  have hprod : eps * eps ≤ x * (1 - x) :=
    mul_le_mul hx (by linarith) he.le hxp.le
  rw [← Real.mul_rpow hxp.le hxq.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos he he) hprod (by linarith)

end CBetaE

end
