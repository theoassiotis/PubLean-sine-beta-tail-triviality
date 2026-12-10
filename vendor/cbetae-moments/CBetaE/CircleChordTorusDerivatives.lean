/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordProductBounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Intrinsic measurable chord derivatives and their Haar integrals -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace

namespace CBetaE

theorem angleMeasure_eq_volume : angleMeasure = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simpa only [ENNReal.ofReal_one, one_smul, angleMeasure] using h.symm

noncomputable def circleChordTorusDerivative (delta : ℝ) (s t : Angle) : ℝ :=
  (2 * ⟪unitPoint t - unitPoint s, (2 * (Real.pi : ℂ) * Complex.I) * unitPoint t⟫) *
    delta * (‖unitPoint t - unitPoint s‖ ^ 2) ^ (delta - 1)

theorem circleChordTorusDerivative_coe (delta : ℝ) (s : Angle) (t : ℝ) :
    circleChordTorusDerivative delta s (t : Angle) = circleChordDerivative delta (unitPoint s) t := rfl

theorem measurable_circleChordTorusDerivative (delta : ℝ) :
    Measurable (fun p : Angle × Angle => circleChordTorusDerivative delta p.1 p.2) := by
  unfold circleChordTorusDerivative
  have hu : Measurable unitPoint := continuous_unitPoint.measurable
  fun_prop

theorem integrable_circleChordTorusDerivative {delta : ℝ} (hd : 0 < delta) (s : Angle) :
    Integrable (circleChordTorusDerivative delta s) angleMeasure := by
  rw [angleMeasure_eq_volume]
  have hm : AEStronglyMeasurable (circleChordTorusDerivative delta s) volume :=
    ((measurable_circleChordTorusDerivative delta).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply ((AddCircle.measurePreserving_mk (1 : ℝ) 0).integrable_comp hm).mp
  exact (intervalIntegrable_circleChordDerivative_center hd s 0 (0 + 1)).1

theorem integral_norm_circleChordTorusDerivative {delta : ℝ} (hd : 0 < delta) (s : Angle) :
    (∫ t, ‖circleChordTorusDerivative delta s t‖ ∂angleMeasure) = 2 * 2 ^ (2 * delta) := by
  rw [angleMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  exact integral_norm_circleChordDerivative_center hd s 0

noncomputable def circleChordTorusProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (delta : ℝ) (z : ι → Angle) (t : Angle) : ℝ :=
  ∑ j ∈ s, (∏ k ∈ s.erase j, ‖unitPoint t - unitPoint (z k)‖ ^ (2 * delta)) *
    circleChordTorusDerivative delta (z j) t

theorem circleChordTorusProductDerivative_coe {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (delta : ℝ) (z : ι → Angle) (t : ℝ) :
    circleChordTorusProductDerivative s delta z (t : Angle) = circleChordProductDerivative s delta z t := rfl

theorem measurable_circleChordTorusProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (delta : ℝ) :
    Measurable (fun p : (ι → Angle) × Angle => circleChordTorusProductDerivative s delta p.1 p.2) := by
  unfold circleChordTorusProductDerivative circleChordTorusDerivative
  have hu : Measurable unitPoint := continuous_unitPoint.measurable
  fun_prop

theorem integrable_circleChordTorusProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) :
    Integrable (circleChordTorusProductDerivative s delta z) angleMeasure := by
  rw [angleMeasure_eq_volume]
  have hm : AEStronglyMeasurable (circleChordTorusProductDerivative s delta z) volume :=
    ((measurable_circleChordTorusProductDerivative s delta).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply ((AddCircle.measurePreserving_mk (1 : ℝ) 0).integrable_comp hm).mp
  exact (intervalIntegrable_circleChordProductDerivative s hd z 0 (0 + 1)).1

theorem integral_norm_circleChordTorusProductDerivative_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) :
    (∫ t, ‖circleChordTorusProductDerivative s delta z t‖ ∂angleMeasure) ≤
      ∑ j ∈ s, (2 ^ (2 * delta)) ^ (s.erase j).card * (2 * 2 ^ (2 * delta)) := by
  rw [angleMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  exact integral_norm_circleChordProductDerivative_le s hd z 0

end CBetaE

end
