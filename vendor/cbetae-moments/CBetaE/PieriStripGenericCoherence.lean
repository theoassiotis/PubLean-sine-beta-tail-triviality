/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerStripBoundary
public import CBetaE.PieriSubsetKernelCoefficients
public import CBetaE.PieriGenericKernel

/-! # Every degree of source strip coherence away from exceptional parameters -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem strip_kernel_sum_generic {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) (r : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (r + 1), topStripKernelTerm delta mu top s) =
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1), lowerStripKernelTerm delta mu top s) +
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, lowerStripKernelTerm delta mu top s) := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  have hxy : ∀ i j, x i ≠ y j + (delta - 1) := by
    intro i j
    simpa only [add_sub_assoc] using pieri_shifted_nodes_ne mu top hi hgeneric i j
  have hy : Function.Injective (fun j => y j + (delta - 1)) :=
    fun i j he => (signatureSpectralNode_strictAnti hd mu).injective (add_right_cancel he)
  have h := pieri_subset_kernel_card x (fun j => y j + (delta - 1)) (1 - delta) r
    (signatureSpectralNode_strictAnti hd top).injective hy hxy
  have hcross (a b : ℝ) :
      (a - (b + (delta - 1)) - (1 - delta)) / (a - (b + (delta - 1))) =
        (a - b) / (a - b + 1 - delta) := by congr 1 <;> ring
  simp_rw [hcross, show -(1 - delta) = delta - 1 by ring, nodeSubsetWeight_translate] at h
  exact h

theorem source_strip_coherence_generic {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) (r : ℕ) :
    (∑ s : TopStripIndex mu top (r + 1), stripHookProduct delta top s.val *
      branchingProduct delta mu.val s.raised.val) =
    (∑ s : LowerStripIndex mu top (r + 1), stripHookProduct delta (s.previous hi) s.val *
      branchingProduct delta (s.previous hi).val top.val) +
    (∑ s : LowerStripIndex mu top r, stripHookProduct delta (s.previous hi) s.val *
      branchingProduct delta (s.previous hi).val top.val) := by
  rw [source_top_strip_sum_identity hd mu top hi,
    source_lower_strip_sum_identity hd mu top hi, source_lower_strip_sum_identity hd mu top hi,
    strip_kernel_sum_generic hd mu top hi hgeneric, mul_add]

end CBetaE

end
