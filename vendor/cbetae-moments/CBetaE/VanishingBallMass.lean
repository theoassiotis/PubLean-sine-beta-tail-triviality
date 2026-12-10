/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BoundaryCoefficientMass

/-! # Finite atomless mass vanishes on shrinking balls -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CBetaE

/-- A finite measure with no atom at x cannot retain positive mass in arbitrarily
small balls. No density estimate or integrability exponent is assumed. -/
theorem tendsto_mass_closedBall {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [IsFiniteMeasure mu] (x : E) (hx : mu {x} = 0) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => mu (Metric.closedBall x (R / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  let s : ℕ → Set E := fun n => Metric.closedBall x (R / ((n : ℝ) + 2))
  have hm (n : ℕ) : NullMeasurableSet (s n) mu := measurableSet_closedBall.nullMeasurableSet
  have ha : Antitone s := by
    intro n m hnm
    apply Metric.closedBall_subset_closedBall
    apply div_le_div_of_nonneg_left hR (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 2
  have ht : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
  have hsub : (⋂ n, s n) ⊆ {x} := by
    intro y hy
    have hd : dist y x ≤ 0 := ge_of_tendsto' ht (fun n => Metric.mem_closedBall.mp (Set.mem_iInter.mp hy n))
    exact Set.mem_singleton_iff.mpr (dist_le_zero.mp hd)
  have hz : mu (⋂ n, s n) = 0 := measure_mono_null hsub hx
  have h := tendsto_measure_iInter_atTop hm ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at h
  exact h

end CBetaE

end
