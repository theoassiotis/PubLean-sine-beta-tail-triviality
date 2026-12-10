/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripGenericCoherence
public import CBetaE.PieriCoherence

/-! # Higher strip source coherence at every positive parameter

Continuity of the actual source sums removes all exceptional parameters.
The base pair is interlacing here; pairs outside that support are a
separate obligation before the full polynomial Pieri rule can be deduced.
-/

@[expose] public section

open Finset
open scoped Topology Classical

namespace CBetaE

theorem continuousAt_stripHookProduct_parameter {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (s : Finset (Fin n)) (hs : mu.CanRaiseSet s) :
    ContinuousAt (fun t : ℝ => stripHookProduct t mu s) delta := by
  dsimp only [stripHookProduct]
  apply tendsto_finsetProd
  intro i _
  apply tendsto_finsetProd
  intro j _
  by_cases h : i < j ∧ i ∉ s ∧ j ∈ s
  · simp only [h]
    have hg := signatureSpectralNode_strip_gap hd mu s hs h.1 h.2.1 h.2.2
    apply ContinuousAt.div
    · apply Continuous.continuousAt
      fun_prop
    · apply Continuous.continuousAt
      fun_prop
    · exact mul_ne_zero (by linarith) (by linarith)
  · simp only [h, ite_false]
    exact continuousAt_const

theorem continuousAt_source_top_strip_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    ContinuousAt (fun t : ℝ => ∑ s : TopStripIndex mu top r, stripHookProduct t top s.val *
      branchingProduct t mu.val s.raised.val) delta := by
  apply tendsto_finsetSum
  intro s _
  exact (continuousAt_stripHookProduct_parameter hd top s.val s.property.2.1).mul
    (continuousAt_branchingProduct_parameter hd mu s.raised s.interlaces)

theorem continuousAt_source_lower_strip_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    ContinuousAt (fun t : ℝ => ∑ s : LowerStripIndex mu top r,
      stripHookProduct t (s.previous hi) s.val * branchingProduct t (s.previous hi).val top.val) delta := by
  apply tendsto_finsetSum
  intro s _
  exact (continuousAt_stripHookProduct_parameter hd (s.previous hi) s.val (s.canRaiseSet hi)).mul
    (continuousAt_branchingProduct_parameter hd (s.previous hi) top (s.interlaces hi))

theorem source_strip_coherence {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerStripIndex mu top (r + 1), stripHookProduct delta (s.previous hi) s.val *
      branchingProduct delta (s.previous hi).val top.val) +
    (∑ s : LowerStripIndex mu top r, stripHookProduct delta (s.previous hi) s.val *
      branchingProduct delta (s.previous hi).val top.val) := by
  apply eq_on_positive_of_finite_exceptions (pieriExceptionalParameters mu top)
    (fun t ht => continuousAt_source_top_strip_sum ht mu top (r + 1))
    (fun t ht => (continuousAt_source_lower_strip_sum ht mu top hi (r + 1)).add
      (continuousAt_source_lower_strip_sum ht mu top hi r)) ?_ delta hd
  intro t ht hgeneric
  exact source_strip_coherence_generic ht mu top hi hgeneric r

end CBetaE

end
