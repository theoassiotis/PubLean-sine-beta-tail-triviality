/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedSourceGenerating

/-! # Full elementary-strip branching compatibility

Every consecutive-rank signature pair is included. Forced wall coordinates
are normalized by the proved source diamond and removed with their original
spectral values retained. Coefficient extraction gives the source recurrence
off a finite exceptional set; continuity of the genuine source sums removes
that exclusion. Impossible moves have empty index sets.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology Classical

namespace CBetaE

theorem strip_branching_compatibility_feasible_generic {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  let P : ℝ[X] := ∑ s : Finset (Fin (n + 1)), C (topStripSourceCoefficient delta mu top s) * X ^ s.card
  let Q : ℝ[X] := ∑ s : Finset (Fin n), C (lowerStripSourceCoefficient delta mu top s) * X ^ s.card
  have hp : P = (1 + X) * Q := by
    apply Polynomial.funext
    intro t
    have h := source_strip_generating_generic hd mu top hlow hupp hgeneric t
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, mul_comm] using h
  rw [add_mul, one_mul] at hp
  have hc := congrArg (fun p : ℝ[X] => p.coeff (r + 1)) hp
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul] at hc
  change (∑ s : Finset (Fin (n + 1)), C (topStripSourceCoefficient delta mu top s) * X ^ s.card).coeff (r + 1) =
    (∑ s : Finset (Fin n), C (lowerStripSourceCoefficient delta mu top s) * X ^ s.card).coeff (r + 1) +
    (∑ s : Finset (Fin n), C (lowerStripSourceCoefficient delta mu top s) * X ^ s.card).coeff r at hc
  simp only [subset_generating_coeff, sum_topStripSourceCoefficient, sum_lowerStripSourceCoefficient] at hc
  exact hc

theorem continuousAt_source_predecessor_strip_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    ContinuousAt (fun t : ℝ => ∑ s : LowerPredecessorStripIndex mu top r,
      stripHookProduct t s.previous s.val * branchingProduct t s.previous.val top.val) delta := by
  apply tendsto_finsetSum
  intro s _
  exact (continuousAt_stripHookProduct_parameter hd s.previous s.val s.canRaiseSet).mul
    (continuousAt_branchingProduct_parameter hd s.previous top s.interlaces)

theorem strip_branching_compatibility_feasible {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  apply eq_on_positive_of_finite_exceptions (pieriExceptionalParameters mu top)
    (fun t ht => continuousAt_source_top_strip_sum ht mu top (r + 1))
    (fun t ht => (continuousAt_source_predecessor_strip_sum ht mu top (r + 1)).add
      (continuousAt_source_predecessor_strip_sum ht mu top r)) ?_ delta hd
  intro t ht hgeneric
  exact strip_branching_compatibility_feasible_generic ht mu top hlow hupp hgeneric r

theorem strip_branching_compatibility {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerPredecessorStripIndex mu top (r + 1), stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) +
    (∑ s : LowerPredecessorStripIndex mu top r, stripHookProduct delta s.previous s.val *
      branchingProduct delta s.previous.val top.val) := by
  by_cases hlow : ∀ k, top.val k.succ ≤ mu.val k
  · by_cases hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1
    · exact strip_branching_compatibility_feasible hd mu top hlow hupp r
    · push Not at hupp
      obtain ⟨k, hk⟩ := hupp
      exact strip_branching_compatibility_of_upper_gap delta mu top k hk r
  · push Not at hlow
    obtain ⟨k, hk⟩ := hlow
    exact strip_branching_compatibility_of_lower_violation delta mu top k hk r

end CBetaE

end
