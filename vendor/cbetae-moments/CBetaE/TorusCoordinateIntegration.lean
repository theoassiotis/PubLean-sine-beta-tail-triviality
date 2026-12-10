/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Torus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability from uniform bounds on one-coordinate sections -/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace CBetaE

theorem integrable_torus_of_uniform_section_bound {n : ℕ} (i : Fin n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : (Fin n → Angle) → E) (hm : Measurable f) (C : ℝ)
    (hsec : ∀ theta, Integrable (fun t => f (Function.update theta i t)) angleMeasure)
    (hbound : ∀ theta, (∫ t, ‖f (Function.update theta i t)‖ ∂angleMeasure) ≤ C) :
    Integrable f (torusMeasure n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Angle) i
    have hp : MeasurePreserving e (torusMeasure (n + 1)) (angleMeasure.prod (torusMeasure n)) :=
      measurePreserving_piFinSuccAbove (fun _ => angleMeasure) i
    have hm' : AEStronglyMeasurable (fun p => f (e.symm p))
        (angleMeasure.prod (torusMeasure n)) :=
      (hm.comp e.symm.measurable).aestronglyMeasurable
    apply (hp.symm.integrable_comp hm.aestronglyMeasurable).mp
    apply (integrable_prod_iff' hm').mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro y
      change Integrable (fun t => f (i.insertNth t y)) angleMeasure
      simpa only [Fin.update_insertNth] using hsec (i.insertNth 0 y)
    · apply (integrable_const C).mono'
        hm'.norm.prod_swap.integral_prod_right'
      apply Filter.Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      change (∫ t, ‖f (i.insertNth t y)‖ ∂angleMeasure) ≤ C
      simpa only [Fin.update_insertNth] using hbound (i.insertNth 0 y)

theorem integral_torus_eq_zero_of_sections {n : ℕ} (i : Fin n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin n → Angle) → E) (hi : Integrable f (torusMeasure n))
    (hsec : ∀ theta, (∫ t, f (Function.update theta i t) ∂angleMeasure) = 0) :
    (∫ theta, f theta ∂torusMeasure n) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Angle) i
    have hp : MeasurePreserving e (torusMeasure (n + 1)) (angleMeasure.prod (torusMeasure n)) :=
      measurePreserving_piFinSuccAbove (fun _ => angleMeasure) i
    have hi' := hp.symm.integrable_comp_of_integrable hi
    rw [← hp.symm.integral_comp' f]
    rw [integral_prod_symm (fun p => f (e.symm p)) hi']
    have he : ∀ y : Fin n → Angle, (∫ t, f (e.symm (t, y)) ∂angleMeasure) = 0 := by
      intro y
      change (∫ t, f (i.insertNth t y) ∂angleMeasure) = 0
      simpa only [Fin.update_insertNth] using hsec (i.insertNth 0 y)
    simp_rw [he]
    exact integral_zero _ _

end CBetaE

end
