/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MatchedEndpointCone
public import CBetaE.FiniteCoordinateTonelli

/-! # Full product coordinates for the equal-mass endpoint cone -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE

noncomputable def matchedConeWeight (n : ℕ) (delta L : ℝ) (w : Fin n ⊕ Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  let u : Fin n → ℝ := fun i => w (.inl i)
  let v : Fin (n + 1) → ℝ := fun i => w (.inr i)
  if v ∈ positiveOrderedCone false (n + 1) L ∧ u ∈ orderedTraceRegion true n (∑ i, v i) then
    traceSimplexKernel delta (∑ i, v i) u * clusterPowerKernel delta v else 0

theorem measurable_matchedConeWeight (n : ℕ) (delta L : ℝ) : Measurable (matchedConeWeight n delta L) := by
  have hu : Measurable (fun w : Fin n ⊕ Fin (n + 1) → ℝ => fun i : Fin n => w (.inl i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hv : Measurable (fun w : Fin n ⊕ Fin (n + 1) → ℝ => fun i : Fin (n + 1) => w (.inr i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hs : Measurable (fun w : Fin n ⊕ Fin (n + 1) → ℝ => ∑ i : Fin (n + 1), w (.inr i)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply (Sum.inr i : Fin n ⊕ Fin (n + 1))
  have hr : Measurable (fun w : Fin n ⊕ Fin (n + 1) → ℝ =>
      traceRow (∑ i : Fin (n + 1), w (.inr i)) (fun i => w (.inl i))) :=
    (measurable_traceRow n).comp
      (f := fun w : Fin n ⊕ Fin (n + 1) → ℝ => (∑ i : Fin (n + 1), w (.inr i), fun i => w (.inl i))) (hs.prodMk hu)
  have hV := (isOpen_positiveOrderedCone false (n + 1) L).measurableSet.preimage hv
  have hU := (isOpen_positiveOrderedRows true (n + 1)).measurableSet.preimage hr
  unfold matchedConeWeight
  apply Measurable.ite (hV.inter hU)
  · exact ((measurable_clusterPowerKernel (n + 1) delta).comp hr).mul
      ((measurable_clusterPowerKernel (n + 1) delta).comp hv)
  · exact measurable_const

/-- Tonelli in the literal product measure used by the source coordinate split. -/
theorem lintegral_matchedConeWeight (n : ℕ) (delta L : ℝ) :
    (∫⁻ w, matchedConeWeight n delta L w) = matchedEndpointIntegral n delta L := by
  rw [lintegral_sum_coordinates _ (measurable_matchedConeWeight n delta L)]
  have hf : Measurable (fun p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      matchedConeWeight n delta L (Sum.elim p.1 p.2)) :=
    (measurable_matchedConeWeight n delta L).comp
      (Measurable.of_eval fun i => Sum.rec
        (fun j => (measurable_pi_apply j).comp measurable_fst)
        (fun j => (measurable_pi_apply j).comp measurable_snd) i)
  rw [lintegral_lintegral_swap hf.aemeasurable, matchedEndpointIntegral]
  have he (v : Fin (n + 1) → ℝ) : traceSimplexIntegral true n delta (∑ i, v i) * clusterPowerKernel delta v =
      ∫⁻ u in orderedTraceRegion true n (∑ i, v i), traceSimplexKernel delta (∑ i, v i) u * clusterPowerKernel delta v := by
    have hc : clusterPowerKernel delta v ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [lintegral_mul_const' _ _ hc]
    rfl
  simp_rw [he]
  rw [setLIntegral_fiber_indicator volume volume (positiveOrderedCone false (n + 1) L)
    (fun v => orderedTraceRegion true n (∑ i, v i))
    (isOpen_positiveOrderedCone false (n + 1) L).measurableSet
    (fun v => (isOpen_orderedTraceRegion true n (∑ i, v i)).measurableSet)
    (fun v u => traceSimplexKernel delta (∑ i, v i) u * clusterPowerKernel delta v)]
  rfl

end CBetaE

end
