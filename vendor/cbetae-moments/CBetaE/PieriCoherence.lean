/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriGenericKernel
public import CBetaE.PieriParameterContinuity
public import Mathlib.Topology.Separation.Hausdorff

/-! # One-box source coherence on every interlacing base pair

Finite exceptional parameters are removed by continuity of the actual source
sums. No kernel identity or continuity estimate is taken as an external input.
Pairs outside the original branching support remain a separate obligation for
the polynomial Pieri theorem.
-/

@[expose] public section

open Finset Set
open scoped Topology Classical

namespace CBetaE

/-- Continuous real functions agreeing off finitely many positive parameters
agree at every positive parameter. -/
theorem eq_on_positive_of_finite_exceptions (s : Finset ℝ) {f g : ℝ → ℝ}
    (hf : ∀ x, 0 < x → ContinuousAt f x) (hg : ∀ x, 0 < x → ContinuousAt g x)
    (heq : ∀ x, 0 < x → x ∉ s → f x = g x) :
    ∀ x, 0 < x → f x = g x := by
  have hdense : Dense ((Set.univ : Set ℝ) \ (s : Set ℝ)) := dense_univ.sdiff_finset s
  have hclosure : Set.Ioi (0 : ℝ) ⊆ closure (Set.Ioi 0 \ (s : Set ℝ)) := by
    have he : Set.Ioi (0 : ℝ) ∩ (Set.univ \ (s : Set ℝ)) = Set.Ioi 0 \ (s : Set ℝ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and]
    simpa only [he] using
      hdense.open_subset_closure_inter (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
  have h : Set.EqOn f g (Set.Ioi 0 \ (s : Set ℝ)) := by
    intro x hx
    exact heq x hx.1 hx.2
  exact h.of_subset_closure (fun x hx => (hf x hx).continuousWithinAt)
    (fun x hx => (hg x hx).continuousWithinAt) Set.sdiff_subset hclosure

/-- The original source coefficients satisfy one-box branching coherence on
an interlacing base pair, for every positive parameter, including delta=1. -/
theorem source_oneBox_coherence {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (∑ k : TopRaiseIndex mu top, oneBoxHookProduct delta top k.val *
      branchingProduct delta mu.val k.raised.val) =
      branchingProduct delta mu.val top.val +
        ∑ k : LowerRemoveIndex mu top, oneBoxHookProduct delta (k.lowered hi) k.val *
          branchingProduct delta (k.lowered hi).val top.val := by
  apply eq_on_positive_of_finite_exceptions (pieriExceptionalParameters mu top)
    (fun t ht => continuousAt_source_top_pieri_sum ht mu top)
    (fun t ht => (continuousAt_branchingProduct_parameter ht mu top hi).add
      (continuousAt_source_lower_pieri_sum ht mu top hi)) ?_ delta hd
  intro t ht hgeneric
  change _ = branchingProduct t mu.val top.val +
    ∑ k : LowerRemoveIndex mu top, oneBoxHookProduct t (k.lowered hi) k.val *
      branchingProduct t (k.lowered hi).val top.val
  rw [source_top_pieri_sum_identity ht mu top hi, source_lower_pieri_sum_identity ht mu top hi]
  have h := pieri_kernel_sum_generic ht mu top hi hgeneric
  rw [sub_eq_iff_eq_add] at h
  rw [h, mul_add, mul_one]

/-- The rational kernel sums themselves agree at all positive parameters;
apparent coincident-node poles are handled through the checked source sums. -/
theorem pieri_kernel_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (∑ k : Fin (n + 1), topPieriKernelTerm delta mu top k) -
      (∑ k : Fin n, lowerPieriKernelTerm delta mu top k) = 1 := by
  have h := source_oneBox_coherence hd mu top hi
  rw [source_top_pieri_sum_identity hd mu top hi, source_lower_pieri_sum_identity hd mu top hi] at h
  have hb := (branchingProduct_pos hd mu.property hi).ne'
  apply (mul_left_cancel₀ hb)
  rw [mul_sub, mul_one]
  linarith only [h]

end CBetaE

end
