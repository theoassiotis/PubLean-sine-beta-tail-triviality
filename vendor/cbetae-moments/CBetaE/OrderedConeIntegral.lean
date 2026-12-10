/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceSimplexHomogeneity

/-! # Radial integration on positive ordered cones -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

noncomputable def clusterPowerKernel {m : ℕ} (delta : ℝ) (z : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((absoluteVandermonde z) ^ (2 * delta) * ∏ i, (z i) ^ (delta - 1))

def positiveOrderedCone (ascending : Bool) (m : ℕ) (L : ℝ) : Set (Fin m → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ traceOrder ascending z ∧ ∑ i, z i < L}

def positiveOrderedRows (ascending : Bool) (m : ℕ) : Set (Fin m → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ traceOrder ascending z}

theorem isOpen_positiveOrderedRows (ascending : Bool) (m : ℕ) : IsOpen (positiveOrderedRows ascending m) := by
  have hp : IsOpen {z : Fin m → ℝ | ∀ i, 0 < z i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ho : IsOpen {z : Fin m → ℝ | traceOrder ascending z} := by
    cases ascending <;> change IsOpen {z : Fin m → ℝ | ∀ i j, i < j → _}
    all_goals
      simp only [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      apply isOpen_iInter_of_finite
      intro _hij
      exact isOpen_lt (continuous_apply _) (continuous_apply _)
  exact hp.inter ho

theorem isOpen_positiveOrderedCone (ascending : Bool) (m : ℕ) (L : ℝ) :
    IsOpen (positiveOrderedCone ascending m L) := by
  have hp : IsOpen {z : Fin m → ℝ | ∀ i, 0 < z i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ho : IsOpen {z : Fin m → ℝ | traceOrder ascending z} := by
    cases ascending <;> change IsOpen {z : Fin m → ℝ | ∀ i j, i < j → _}
    all_goals
      simp only [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      apply isOpen_iInter_of_finite
      intro _hij
      exact isOpen_lt (continuous_apply _) (continuous_apply _)
  exact hp.inter (ho.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))

theorem measurable_clusterPowerKernel (m : ℕ) (delta : ℝ) : Measurable (@clusterPowerKernel m delta) := by
  unfold clusterPowerKernel absoluteVandermonde
  fun_prop

theorem traceRow_mem_positiveOrderedCone {n : ℕ} (ascending : Bool) (L s : ℝ) (t : Fin n → ℝ) :
    traceRow s t ∈ positiveOrderedCone ascending (n + 1) L ↔
      s ∈ Ioo 0 L ∧ t ∈ orderedTraceRegion ascending n s := by
  constructor
  · rintro ⟨hp, ho, hL⟩
    rw [sum_traceRow] at hL
    have hs : 0 < s := by
      rw [← sum_traceRow s t]
      exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    exact ⟨⟨hs, hL⟩, hp, ho⟩
  · rintro ⟨hs, hp, ho⟩
    exact ⟨hp, ho, by simpa only [sum_traceRow] using hs.2⟩

/-- Weighted radial disintegration of a Vandermonde cluster. The complete
angular integral is finite and strictly positive for every positive delta. -/
theorem lintegral_positiveOrderedCone (ascending : Bool) (n : ℕ) {delta : ℝ}
    (hd : 0 < delta) (L p : ℝ) :
    (∫⁻ z in positiveOrderedCone ascending (n + 1) L,
      clusterPowerKernel delta z * ENNReal.ofReal ((∑ i, z i) ^ p)) =
      traceSimplexIntegral ascending n delta 1 * ∫⁻ s : ℝ in Ioo 0 L,
        ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta + p - 1)) := by
  have hf : Measurable (fun z : Fin (n + 1) → ℝ =>
      clusterPowerKernel delta z * ENNReal.ofReal ((∑ i, z i) ^ p)) :=
    (measurable_clusterPowerKernel (n + 1) delta).mul (by fun_prop)
  rw [← lintegral_indicator (isOpen_positiveOrderedCone ascending (n + 1) L).measurableSet,
    lintegral_traceRow _ (hf.indicator (isOpen_positiveOrderedCone ascending (n + 1) L).measurableSet),
    ← lintegral_const_mul' _ _ (traceSimplexIntegral_lt_top ascending n hd).ne,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo 0 L
  · rw [indicator_of_mem hs]
    have he : (fun t : Fin n → ℝ => (positiveOrderedCone ascending (n + 1) L).indicator
        (fun z => clusterPowerKernel delta z * ENNReal.ofReal ((∑ i, z i) ^ p)) (traceRow s t)) =
        fun t => (orderedTraceRegion ascending n s).indicator (traceSimplexKernel delta s) t * ENNReal.ofReal (s ^ p) := by
      funext t
      by_cases ht : t ∈ orderedTraceRegion ascending n s
      · rw [indicator_of_mem ((traceRow_mem_positiveOrderedCone ascending L s t).mpr ⟨hs, ht⟩),
          indicator_of_mem ht, sum_traceRow]
        rfl
      · rw [indicator_of_notMem (by intro h; exact ht ((traceRow_mem_positiveOrderedCone ascending L s t).mp h).2),
          indicator_of_notMem ht, zero_mul]
    rw [he, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator (isOpen_orderedTraceRegion ascending n s).measurableSet,
      ← traceSimplexIntegral, traceSimplexIntegral_scale ascending n delta hs.1]
    have hpow : ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) * ENNReal.ofReal (s ^ p) =
        ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta + p - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le, ← Real.rpow_add hs.1]
      congr 2
      ring
    calc
      _ = traceSimplexIntegral ascending n delta 1 *
          (ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) * ENNReal.ofReal (s ^ p)) := by ring
      _ = _ := by rw [hpow]
  · rw [indicator_of_notMem hs]
    have he : (fun t : Fin n → ℝ => (positiveOrderedCone ascending (n + 1) L).indicator
        (fun z => clusterPowerKernel delta z * ENNReal.ofReal ((∑ i, z i) ^ p)) (traceRow s t)) = 0 := by
      funext t
      exact indicator_of_notMem (by intro h; exact hs ((traceRow_mem_positiveOrderedCone ascending L s t).mp h).1) _
    rw [he]
    exact lintegral_zero

end CBetaE

end
