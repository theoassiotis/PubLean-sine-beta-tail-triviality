/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Reindexing finite real-coordinate integrals -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE

/-- A permutation of the coordinate labels preserves the full Lebesgue integral.
The measurable-equivalence version needs no measurability premise on f. -/
theorem lintegral_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (J → ℝ) → ℝ≥0∞) :
    (∫⁻ x : J → ℝ, f x) = ∫⁻ x : I → ℝ, f (fun j => x (e.symm j)) := by
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, eq_rec_constant, cast_eq] using
    (volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e).lintegral_map_equiv f _

/-- Tonelli after splitting the labels into two disjoint sets. -/
theorem lintegral_sum_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (f : (I ⊕ J → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ a : I → ℝ, ∫⁻ b : J → ℝ, f (Sum.elim a b) := by
  have he : (∫⁻ x, f x) = ∫⁻ p : (I → ℝ) × (J → ℝ), f (Sum.elim p.1 p.2) := by
    exact ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => ℝ)).lintegral_map_equiv f _)
  rw [he, Measure.volume_eq_prod (I → ℝ) (J → ℝ)]
  apply lintegral_prod
  exact (hf.comp (Measurable.of_eval fun i => Sum.rec
    (fun j => (measurable_pi_apply j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd) i)).aemeasurable

end CBetaE

end
