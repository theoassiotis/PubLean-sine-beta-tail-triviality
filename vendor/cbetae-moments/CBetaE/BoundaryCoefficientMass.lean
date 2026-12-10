/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BoundaryLayers
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Coefficient finiteness implies vanishing continuous boundary-layer mass -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

noncomputable def coefficientMeasure (k q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    Measure (FreeIndex k q → ℝ) :=
  volume.withDensity (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb))

theorem coefficientMeasure_region (k q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    coefficientMeasure k q beta hb (region k q) = leadingCoefficient k q beta hb :=
  withDensity_apply _ (isClosed_region k q).measurableSet

theorem coefficientMeasure_boundary_zero (k q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    coefficientMeasure k q beta hb (region k q \ strictRegion k q) = 0 :=
  withDensity_absolutelyContinuous volume _ (volume_region_sdiff_strictRegion k q)

theorem coefficientMeasure_boundaryLayer (k q : ℕ) (beta : ℝ) (hb : 0 < beta) (eta : ℝ) :
    coefficientMeasure k q beta hb (boundaryLayer k q eta) =
      ∫⁻ x in boundaryLayer k q eta, arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x :=
  withDensity_apply _ (isClosed_boundaryLayer k q eta).measurableSet

/-- This uses exactly the source finiteness premise, with no extra domination assumption. -/
theorem tendsto_coefficient_boundary_mass (k q : ℕ) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    Tendsto (fun n : ℕ => coefficientMeasure k q beta hb
      (boundaryLayer k q (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  let s : ℕ → Set (FreeIndex k q → ℝ) := fun n => boundaryLayer k q (1 / ((n : ℝ) + 1))
  have hm (n : ℕ) : NullMeasurableSet (s n) (coefficientMeasure k q beta hb) :=
    (isClosed_boundaryLayer k q _).measurableSet.nullMeasurableSet
  have ha : Antitone s := by
    intro n m hnm
    apply boundaryLayer_mono
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hf : coefficientMeasure k q beta hb (s 0) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    rw [coefficientMeasure_region]
    exact hfin
  have hz : coefficientMeasure k q beta hb (⋂ n, s n) = 0 :=
    measure_mono_null (iInter_boundaryLayer_subset_boundary k q)
      (coefficientMeasure_boundary_zero k q beta hb)
  have h := tendsto_measure_iInter_atTop hm ha ⟨0, hf⟩
  rw [hz] at h
  simpa only [Function.comp_def, s] using h

end CBetaE.Continuous

end
