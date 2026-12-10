/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceCoordinates

/-! # Changing which trace-constrained variable is eliminated -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace CBetaE

noncomputable def tracePivotSwap {n : ℕ} (s : ℝ) (j : Fin n) (t : Fin n → ℝ) : Fin n → ℝ :=
  Function.update t j (s - ∑ i, t i)

theorem measurable_tracePivotSwap {n : ℕ} (s : ℝ) (j : Fin n) : Measurable (tracePivotSwap s j) := by
  unfold tracePivotSwap
  apply Measurable.of_eval
  intro i
  by_cases he : i = j
  · subst i
    simp only [Function.update_self]
    exact measurable_const.sub (Finset.measurable_sum _ fun _ _ => measurable_pi_apply _)
  · simp only [Function.update_of_ne he]
    exact measurable_pi_apply _

theorem sum_fin_insertNth {n : ℕ} (j : Fin (n + 1)) (a : ℝ) (u : Fin n → ℝ) :
    ∑ i, Fin.insertNth j a u i = a + ∑ i, u i := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem measurable_fin_insertNth {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth j p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simpa only [Fin.insertNth_apply_same] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simpa only [Fin.insertNth_apply_succAbove, Function.comp_def] using (measurable_pi_apply k).comp measurable_snd

theorem lintegral_fin_insertNth {n : ℕ} (j : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t) = ∫⁻ a : ℝ, ∫⁻ u : Fin n → ℝ, f (Fin.insertNth j a u) := by
  have he : (∫⁻ t, f t) = ∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.insertNth j p.1 p.2) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply] using
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm).lintegral_map_equiv f _
  rw [he, Measure.volume_eq_prod ℝ (Fin n → ℝ)]
  exact lintegral_prod _ ((hf.comp (measurable_fin_insertNth j)).aemeasurable)

theorem tracePivotSwap_insertNth {n : ℕ} (s : ℝ) (j : Fin (n + 1)) (a : ℝ) (u : Fin n → ℝ) :
    tracePivotSwap s j (Fin.insertNth j a u) = Fin.insertNth j ((s - ∑ i, u i) - a) u := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp only [tracePivotSwap, Function.update_self, Fin.insertNth_apply_same, sum_fin_insertNth]
    ring
  · simp only [tracePivotSwap, Function.update_of_ne (Fin.succAbove_ne j k), Fin.insertNth_apply_succAbove]

/-- Replacing the deleted variable by any surviving variable preserves the
free-coordinate measure, with unit absolute Jacobian. -/
theorem lintegral_tracePivotSwap {n : ℕ} (s : ℝ) (j : Fin n)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f (tracePivotSwap s j t)) = ∫⁻ t, f t := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.insertNth j p.1 p.2)) :=
      hf.comp (measurable_fin_insertNth j)
    have hs : Measurable (fun p : ℝ × (Fin n → ℝ) => f (tracePivotSwap s j (Fin.insertNth j p.1 p.2))) :=
      (hf.comp (measurable_tracePivotSwap s j)).comp (measurable_fin_insertNth j)
    have hfs : Measurable (fun t => f (tracePivotSwap s j t)) := hf.comp (measurable_tracePivotSwap s j)
    rw [lintegral_fin_insertNth j _ hfs]
    calc
      _ = ∫⁻ u : Fin n → ℝ, ∫⁻ a : ℝ, f (tracePivotSwap s j (Fin.insertNth j a u)) :=
        lintegral_lintegral_swap hs.aemeasurable
      _ = ∫⁻ u : Fin n → ℝ, ∫⁻ a : ℝ, f (Fin.insertNth j a u) := by
        apply lintegral_congr
        intro u
        simp_rw [tracePivotSwap_insertNth]
        have hfu : Measurable (fun a : ℝ => f (Fin.insertNth j a u)) := by
          apply hf.comp
          exact (measurable_fin_insertNth j).comp (measurable_id.prodMk measurable_const)
        exact (volume.measurePreserving_sub_left (s - ∑ i, u i)).lintegral_comp hfu
      _ = ∫⁻ a : ℝ, ∫⁻ u : Fin n → ℝ, f (Fin.insertNth j a u) :=
        (lintegral_lintegral_swap hc.aemeasurable).symm
      _ = _ := (lintegral_fin_insertNth j f hf).symm

/-- The updated row is the original trace row with its zeroth and j+1 entries exchanged. -/
theorem traceRow_pivotSwap {n : ℕ} (s : ℝ) (j : Fin n) (t : Fin n → ℝ) :
    traceRow s (tracePivotSwap s j t) = fun i => traceRow s t (Equiv.swap 0 j.succ i) := by
  have hsum : ∑ i, tracePivotSwap s j t i = s - t j := by
    unfold tracePivotSwap
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
    have he : (Finset.univ \ {j} : Finset (Fin n)) = Finset.univ.erase j := by ext i; simp
    rw [he]
    have h := Finset.sum_erase_add Finset.univ t (Finset.mem_univ j)
    linarith
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [traceRow_zero, hsum, Equiv.swap_apply_left, traceRow_succ]
    ring
  · by_cases hk : k = j
    · subst k
      rw [traceRow_succ, tracePivotSwap, Function.update_self, Equiv.swap_apply_right, traceRow_zero]
    · have h₀ : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
      have hj : k.succ ≠ j.succ := fun h => hk (Fin.succ_inj.mp h)
      rw [traceRow_succ, tracePivotSwap, Function.update_of_ne hk, Equiv.swap_apply_of_ne_of_ne h₀ hj, traceRow_succ]

end CBetaE

end
