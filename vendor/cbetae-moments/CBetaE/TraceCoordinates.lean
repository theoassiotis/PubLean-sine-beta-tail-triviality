/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DirichletSimplex
public import CBetaE.FiniteCoordinateTonelli
public import Mathlib.MeasureTheory.Group.Prod

/-! # Lebesgue coordinates separating the sum of a finite real vector -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace CBetaE

/-- The first entry is determined by the prescribed sum. -/
noncomputable def traceRow {n : ℕ} (s : ℝ) (t : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (s - ∑ i, t i) t

@[simp] theorem traceRow_zero {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    traceRow s t 0 = s - ∑ i, t i := Fin.cons_zero _ _

@[simp] theorem traceRow_succ {n : ℕ} (s : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    traceRow s t i.succ = t i := Fin.cons_succ _ _ _

@[simp] theorem sum_traceRow {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    ∑ i, traceRow s t i = s := by
  rw [Fin.sum_univ_succ]
  simp only [traceRow_zero, traceRow_succ, sub_add_cancel]

theorem measurable_traceRow (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => traceRow p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst.sub (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd)
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Separate the total sum from the n surviving coordinates. The Jacobian is
one; the identity is proved by translation and Tonelli, including n=0. -/
theorem lintegral_traceRow {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y) = ∫⁻ s : ℝ, ∫⁻ t : Fin n → ℝ, f (traceRow s t) := by
  have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) :=
    hf.comp (Measurable.of_eval fun i => Fin.cases measurable_fst
      (fun j => (measurable_pi_apply j).comp measurable_snd) i)
  have ht : Measurable (fun p : ℝ × (Fin n → ℝ) => f (traceRow p.1 p.2)) :=
    hf.comp (measurable_traceRow n)
  rw [lintegral_fin_cons _ hf, lintegral_lintegral_swap hc.aemeasurable]
  calc
    _ = ∫⁻ t : Fin n → ℝ, ∫⁻ s : ℝ, f (traceRow s t) := by
      apply lintegral_congr
      intro t
      exact ((measurePreserving_sub_right volume (∑ i, t i)).lintegral_comp
        (hf.comp (Measurable.of_eval fun i => Fin.cases measurable_id
          (fun _ => measurable_const) i))).symm
    _ = _ := (lintegral_lintegral_swap ht.aemeasurable).symm

end CBetaE

end
