/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordProducts

/-! # Uniform bounds independent of the chord centers -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem circleChordWeight_nonneg (delta : ℝ) (s : Angle) (t : ℝ) :
    0 ≤ circleChordWeight delta (unitPoint s) t :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem norm_circleChordWeight_le {delta : ℝ} (hd : 0 < delta) (s : Angle) (t : ℝ) :
    ‖circleChordWeight delta (unitPoint s) t‖ ≤ 2 ^ (2 * delta) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (circleChordWeight_nonneg delta s t)]
  apply Real.rpow_le_rpow (norm_nonneg _)
  · calc
      ‖unitPoint (t : Angle) - unitPoint s‖ ≤ ‖unitPoint (t : Angle)‖ + ‖unitPoint s‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_unitPoint]; norm_num
  · positivity

theorem norm_circleChordProduct_le {ι : Type*} (s : Finset ι)
    {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (t : ℝ) :
    ‖circleChordProduct s delta z t‖ ≤ (2 ^ (2 * delta)) ^ s.card := by
  unfold circleChordProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ s, (2 : ℝ) ^ (2 * delta) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_circleChordWeight_le hd (z j) t)
    _ = _ := prod_const _

theorem norm_circleChordProductDerivative_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (t : ℝ) :
    ‖circleChordProductDerivative s delta z t‖ ≤
      ∑ j ∈ s, (2 ^ (2 * delta)) ^ (s.erase j).card *
        ‖circleChordDerivative delta (unitPoint (z j)) t‖ := by
  unfold circleChordProductDerivative
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_circleChordProduct_le (s.erase j) hd z t) (norm_nonneg _)

theorem integral_norm_circleChordProductDerivative_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (a : ℝ) :
    (∫ t in a..a + 1, ‖circleChordProductDerivative s delta z t‖) ≤
      ∑ j ∈ s, (2 ^ (2 * delta)) ^ (s.erase j).card * (2 * 2 ^ (2 * delta)) := by
  have hi := fun j (_ : j ∈ s) =>
    ((intervalIntegrable_circleChordDerivative_center hd (z j) a (a + 1)).norm).const_mul
      ((2 ^ (2 * delta)) ^ (s.erase j).card)
  have his : IntervalIntegrable (fun t => ∑ j ∈ s,
      (2 ^ (2 * delta)) ^ (s.erase j).card * ‖circleChordDerivative delta (unitPoint (z j)) t‖)
      volume a (a + 1) := by
    convert IntervalIntegrable.sum s hi using 1
    funext t
    simp only [Finset.sum_apply]
  calc
    _ ≤ ∫ t in a..a + 1, ∑ j ∈ s,
        (2 ^ (2 * delta)) ^ (s.erase j).card * ‖circleChordDerivative delta (unitPoint (z j)) t‖ :=
      intervalIntegral.integral_mono (by linarith)
        (intervalIntegrable_circleChordProductDerivative s hd z a (a + 1)).norm his
        (norm_circleChordProductDerivative_le s hd z)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi]
      apply sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul, integral_norm_circleChordDerivative_center hd]

end CBetaE

end
