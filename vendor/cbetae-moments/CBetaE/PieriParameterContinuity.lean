/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerBoundary
public import CBetaE.PieriTopBoundary
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp

/-! # Parameter continuity of the actual source sums

All division bounds follow from positive Pochhammer starts and addable-corner
gaps. Kernel terms are not declared continuous by ignoring their apparent poles.
-/

@[expose] public section

open Finset
open scoped Topology Classical

namespace CBetaE

@[fun_prop]
theorem continuous_rising (m : ℕ) : Continuous (fun x : ℝ => rising x m) := by
  simp_rw [rising_eq_prod]
  exact continuous_finsetProd _ (fun j _ => continuous_id.add continuous_const)

theorem continuousAt_branchFactor_parameter {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) :
    ContinuousAt (fun t : ℝ => branchFactor t a b c d s) delta := by
  have haR : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hbR : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hp : 0 < (b : ℝ) - c + delta * s + 1 := by linarith
  have hq : 0 < (a : ℝ) - c + delta * s + delta := by linarith
  unfold branchFactor
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    fun_prop
  · apply Continuous.continuousAt
    fun_prop
  · exact (mul_pos (rising_pos hp _) (rising_pos hq _)).ne'

theorem continuousAt_branchingProduct_parameter {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    ContinuousAt (fun t : ℝ => branchingProduct t mu.val top.val) delta := by
  unfold branchingProduct
  apply tendsto_finsetProd
  intro i _
  apply tendsto_finsetProd
  intro j _
  by_cases hij : i ≤ j
  · simp only [hij, ite_true]
    exact continuousAt_branchFactor_parameter hd ((mu.property hij).trans (hi i).2) (mu.property hij)
  · simp only [hij, ite_false]
    exact continuousAt_const

@[fun_prop]
theorem continuous_signatureSpectralNode {n : ℕ} (top : Signature n) (k : Fin n) :
    Continuous (fun t : ℝ => signatureSpectralNode t top k) := by
  unfold signatureSpectralNode
  fun_prop

theorem continuousAt_oneBoxHookProduct_parameter {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (k : Fin n) (hk : top.CanRaise k) :
    ContinuousAt (fun t : ℝ => oneBoxHookProduct t top k) delta := by
  dsimp only [oneBoxHookProduct]
  apply tendsto_finsetProd
  intro j _
  by_cases hj : j < k
  · simp only [hj, ite_true]
    have hg := signatureSpectralNode_addable_gap hd top k hk j hj
    apply ContinuousAt.div
    · apply Continuous.continuousAt
      fun_prop
    · apply Continuous.continuousAt
      fun_prop
    · exact mul_ne_zero (by linarith) (by linarith)
  · simp only [hj, ite_false]
    exact continuousAt_const

theorem continuousAt_source_top_pieri_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) :
    ContinuousAt (fun t : ℝ => ∑ k : TopRaiseIndex mu top,
      oneBoxHookProduct t top k.val * branchingProduct t mu.val k.raised.val) delta := by
  apply tendsto_finsetSum
  intro k _
  exact (continuousAt_oneBoxHookProduct_parameter hd top k.val k.property.1).mul
    (continuousAt_branchingProduct_parameter hd mu k.raised k.interlaces)

theorem continuousAt_source_lower_pieri_sum {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    ContinuousAt (fun t : ℝ => ∑ k : LowerRemoveIndex mu top,
      oneBoxHookProduct t (k.lowered hi) k.val *
        branchingProduct t (k.lowered hi).val top.val) delta := by
  apply tendsto_finsetSum
  intro k _
  exact (continuousAt_oneBoxHookProduct_parameter hd (k.lowered hi) k.val (k.canRaise hi)).mul
    (continuousAt_branchingProduct_parameter hd (k.lowered hi) top (k.interlaces hi))

end CBetaE

end
