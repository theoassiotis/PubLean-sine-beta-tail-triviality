/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerRaiseIdentity
public import CBetaE.PieriTopCoefficientBridge
public import CBetaE.PieriInterlacingNodeBounds
public import CBetaE.PieriRationalKernel

/-! # Matching the lower side of source one-box coherence

For a valid lower increment, the original branching ratio times the rational
lower kernel is exactly the one-box hook product of the predecessor.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The lower-side rational kernel, indexed by a potential removed box. -/
noncomputable def lowerPieriKernelTerm {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) : ℝ :=
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  (∏ j ∈ Finset.univ.erase k, (y k - y j + delta - 1) / (y k - y j)) *
    ∏ i : Fin (n + 1), (x i - y k) / (x i - y k + 1 - delta)

/-- All pole exclusions in this cancellation follow from source order and
interlacing. There is no generic-parameter or strict-interlacing premise. -/
theorem lowerRaiseRatio_mul_lowerKernel {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) (hk : mu.CanRaise k)
    (hi : Interlaces mu.val top.val) (hi' : Interlaces (mu.raise k hk).val top.val) :
    branchingLowerRaiseNodeRatio delta mu top k *
      lowerPieriKernelTerm delta (mu.raise k hk) top k = oneBoxHookProduct delta mu k := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  let r : Fin n → ℝ := fun j => if j < k then
    ((y j - y k + delta - 1) * (x j.castSucc - y k - delta)) /
      ((y j - y k) * (x j.castSucc - y k - 1))
    else if k < j then
      ((y k - x j.succ + delta) * (y k - y j + 1)) /
        ((y k - y j + delta) * (y k - x j.succ + 1))
    else ((y k - x k.succ + delta) * (x k.castSucc - y k - delta)) /
      ((y k - x k.succ + 1) * (x k.castSucc - y k - 1))
  let v : Fin n → ℝ := fun j => if j = k then 1 else
    (y k + 1 - y j + delta - 1) / (y k + 1 - y j)
  let p : Fin (n + 1) → ℝ := fun i => (x i - y k - 1) / (x i - y k - delta)
  let w : Fin n → ℝ := fun j => if j = k then p k.castSucc * p k.succ
    else if j < k then p j.castSucc else p j.succ
  let h : Fin n → ℝ := fun j => if j < k then
    ((y j - y k - delta) * (y j - y k + delta - 1)) /
      ((y j - y k) * (y j - y k - 1)) else 1
  have htop : mu.val k < top.val k.castSucc := by
    have ht : mu.val k + 1 ≤ top.val k.castSucc := by
      simpa only [Signature.raise_val, ite_true] using (hi' k).2
    omega
  have hl : lowerPieriKernelTerm delta (mu.raise k hk) top k =
      (∏ j : Fin n, v j) * ∏ i : Fin (n + 1), p i := by
    dsimp only [lowerPieriKernelTerm]
    have hp (i : Fin (n + 1)) :
        (signatureSpectralNode delta top i - signatureSpectralNode delta (mu.raise k hk) k) /
          (signatureSpectralNode delta top i - signatureSpectralNode delta (mu.raise k hk) k + 1 - delta) =
        p i := by
      simp only [signatureSpectralNode_raise, ite_true]
      dsimp only [p, x, y]
      congr 1 <;> ring
    simp_rw [hp]
    congr 1
    rw [prod_univ_erase_eq_ite]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = k
    · simp only [hj, ne_eq, not_true_eq_false, ite_false, v, ite_true]
    · simp only [hj, ne_eq, not_false_eq_true, ite_true, v, ite_false,
        signatureSpectralNode_raise, add_zero]
      rfl
  have hc (j : Fin n) : r j * (v j * w j) = h j := by
    rcases lt_trichotomy j k with hj | he | hj
    · have hg := signatureSpectralNode_addable_gap hd mu k hk j hj
      have hx := interlacing_node_upper_gap_strict hd mu top j k hj.le
        (lt_of_lt_of_le (hk j hj) (hi j).2)
      change 1 + delta ≤ y j - y k at hg
      change 1 + delta ≤ x j.castSucc - y k at hx
      have hn0 : y j - y k ≠ 0 := by linarith
      have hn1 : y j - y k - 1 ≠ 0 := by linarith
      have hn2 : y k + 1 - y j ≠ 0 := by linarith
      have hn3 : x j.castSucc - y k - 1 ≠ 0 := by linarith
      have hn4 : x j.castSucc - y k - delta ≠ 0 := by linarith
      simp only [r, v, w, h, hj, ne_of_lt hj, not_lt_of_ge hj.le, ite_true, ite_false, p]
      field_simp [hn0, hn1, hn2, hn3, hn4]
      ring
    · subst j
      have hx := interlacing_node_upper_gap_strict hd mu top k k le_rfl htop
      have hy := interlacing_node_lower_gap hd mu top hi k k le_rfl
      change 1 + delta ≤ x k.castSucc - y k at hx
      change 0 ≤ y k - x k.succ at hy
      have hn1 : y k - x k.succ + 1 ≠ 0 := by linarith
      have hn2 : x k.castSucc - y k - 1 ≠ 0 := by linarith
      have hn3 : x k.castSucc - y k - delta ≠ 0 := by linarith
      have hn4 : x k.succ - y k - delta ≠ 0 := by linarith
      simp only [r, v, w, h, lt_self_iff_false, ite_false, ite_true, one_mul, p]
      field_simp [hn1, hn2, hn3, hn4]
      ring
    · have hg := signatureSpectralNode_gap hd mu hj
      have hy := interlacing_node_lower_gap hd mu top hi k j hj.le
      change delta ≤ y k - y j at hg
      change 0 ≤ y k - x j.succ at hy
      have hn1 : y k - y j + delta ≠ 0 := by linarith
      have hn2 : y k - x j.succ + 1 ≠ 0 := by linarith
      have hn3 : y k + 1 - y j ≠ 0 := by linarith
      have hn4 : x j.succ - y k - delta ≠ 0 := by linarith
      simp only [r, v, w, h, hj, ne_of_gt hj, not_lt_of_ge hj.le, ite_true, ite_false, p]
      field_simp [hn1, hn2, hn3, hn4]
      ring
  rw [hl, ← prod_lowerRaise_top_partition k p]
  change (∏ j : Fin n, r j) * ((∏ j : Fin n, v j) * (∏ j : Fin n, w j)) = _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hc]
  rfl

/-- The lower-side coefficient identity for the actual source products. -/
theorem source_lower_pieri_coefficient_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) (hk : mu.CanRaise k)
    (hi : Interlaces mu.val top.val) (hi' : Interlaces (mu.raise k hk).val top.val) :
    oneBoxHookProduct delta mu k * branchingProduct delta mu.val top.val =
      branchingProduct delta (mu.raise k hk).val top.val *
        lowerPieriKernelTerm delta (mu.raise k hk) top k := by
  rw [branchingProduct_raise_lower_spectral hd mu top k hk hi hi', mul_assoc,
    lowerRaiseRatio_mul_lowerKernel hd mu top k hk hi hi', mul_comm]

end CBetaE

end
