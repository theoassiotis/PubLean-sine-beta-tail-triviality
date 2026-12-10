/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopCoefficientBridge
import Mathlib.Tactic.Push

/-! # Vanishing of forbidden top increments in the source kernel

Both failures of an increment, losing signature order or losing interlacing,
produce a literal zero lower-node factor. This includes delta=1; no generic
parameter or strict-interlacing assumption is used.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem topPieriKernelTerm_eq_zero_of_wall {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1))
    (j : Fin n) (hj : j.succ = k) (hpart : mu.val j = top.val k) :
    topPieriKernelTerm delta mu top k = 0 := by
  have hnode : signatureSpectralNode delta top k - signatureSpectralNode delta mu j = 0 := by
    rw [signatureSpectralNode_cross_sub, hpart, ← hj]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_self]
    ring
  dsimp only [topPieriKernelTerm]
  have hp : (∏ l : Fin n,
      (signatureSpectralNode delta top k - signatureSpectralNode delta mu l) /
        (signatureSpectralNode delta top k - signatureSpectralNode delta mu l + 1 - delta)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hnode, zero_div]
  rw [hp, mul_zero]

theorem topPieriKernelTerm_eq_zero_of_not_canRaise {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : Fin (n + 1)) (hk : ¬ top.CanRaise k) : topPieriKernelTerm delta mu top k = 0 := by
  simp only [Signature.CanRaise] at hk
  push Not at hk
  obtain ⟨j, hj, hpart⟩ := hk
  have hval : top.val j = top.val k := le_antisymm hpart (top.property hj.le)
  let p : Fin n := ⟨k.val - 1, by have hj' := j.isLt; omega⟩
  have hpk : p.succ = k := by
    apply Fin.ext
    dsimp only [p, Fin.val_succ]
    have hj' : j.val < k.val := hj
    omega
  have hjp : j ≤ p.castSucc := by
    change j.val ≤ k.val - 1
    have hj' : j.val < k.val := hj
    omega
  have hple : p.castSucc ≤ k := by
    change k.val - 1 ≤ k.val
    omega
  have hpval : top.val p.castSucc = top.val k := le_antisymm
    ((top.property hjp).trans hval.le) (top.property hple)
  have hmval : mu.val p = top.val k := by
    have h := hi p
    rw [hpk, hpval] at h
    omega
  exact topPieriKernelTerm_eq_zero_of_wall delta mu top k p hpk hmval

theorem topPieriKernelTerm_eq_zero_of_not_interlaces {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : Fin (n + 1)) (hk : top.CanRaise k)
    (hbad : ¬ Interlaces mu.val (top.raise k hk).val) :
    topPieriKernelTerm delta mu top k = 0 := by
  by_contra hne
  apply hbad
  intro j
  constructor
  · by_cases hj : j.succ = k
    · have hneq : mu.val j ≠ top.val k := by
        intro he
        exact hne (topPieriKernelTerm_eq_zero_of_wall delta mu top k j hj he)
      have h := (hi j).1
      rw [hj] at h
      simp only [Signature.raise_val, hj, ite_true]
      omega
    · simpa only [Signature.raise_val, hj, ite_false, Nat.add_zero] using (hi j).1
  · have h := (hi j).2
    simp only [Signature.raise_val]
    split_ifs <;> omega

/-- The actual finite set of admissible source top increments. -/
def TopRaiseIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :=
  {k : Fin (n + 1) // top.CanRaise k ∧
    Interlaces mu.val (fun j => top.val j + if j = k then 1 else 0)}

namespace TopRaiseIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Finite (TopRaiseIndex mu top) := by
  unfold TopRaiseIndex
  infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Fintype (TopRaiseIndex mu top) := Fintype.ofFinite _

/-- The new top signature specified by a valid source increment. -/
def raised {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : TopRaiseIndex mu top) : Signature (n + 1) := top.raise k.val k.property.1

theorem interlaces {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : TopRaiseIndex mu top) : Interlaces mu.val k.raised.val := k.property.2

end TopRaiseIndex

theorem topPieriKernelTerm_pos_of_valid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : TopRaiseIndex mu top) : 0 < topPieriKernelTerm delta mu top k.val := by
  have h := source_top_pieri_coefficient_identity hd mu top k.val k.property.1 hi k.interlaces
  have hpos : 0 < oneBoxHookProduct delta top k.val *
      branchingProduct delta mu.val k.raised.val :=
    mul_pos (oneBoxHookProduct_pos hd top k.val k.property.1)
      (branchingProduct_pos hd mu.property k.interlaces)
  change 0 < oneBoxHookProduct delta top k.val *
    branchingProduct delta mu.val (top.raise k.val k.property.1).val at hpos
  rw [h] at hpos
  exact (mul_pos_iff_of_pos_left (branchingProduct_pos hd mu.property hi)).mp hpos

/-- Positivity is equivalent to admissibility of the complete source move. -/
theorem topPieriKernelTerm_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : Fin (n + 1)) :
    0 < topPieriKernelTerm delta mu top k ↔
      top.CanRaise k ∧ Interlaces mu.val (fun j => top.val j + if j = k then 1 else 0) := by
  constructor
  · intro hp
    have hk : top.CanRaise k := by
      by_contra h
      rw [topPieriKernelTerm_eq_zero_of_not_canRaise delta mu top hi k h] at hp
      exact lt_irrefl _ hp
    refine ⟨hk, ?_⟩
    by_contra h
    have hz := topPieriKernelTerm_eq_zero_of_not_interlaces delta mu top hi k hk h
    rw [hz] at hp
    exact lt_irrefl _ hp
  · intro hk
    exact topPieriKernelTerm_pos_of_valid hd mu top hi ⟨k, hk⟩

/-- The complete top-side sum, including all boundary cases, is exactly the
sum of rational kernel terms. Only genuine source moves occur on the left. -/
theorem source_top_pieri_sum_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (∑ k : TopRaiseIndex mu top, oneBoxHookProduct delta top k.val *
      branchingProduct delta mu.val k.raised.val) =
      branchingProduct delta mu.val top.val * ∑ k : Fin (n + 1), topPieriKernelTerm delta mu top k := by
  have heq : (∑ k : TopRaiseIndex mu top, topPieriKernelTerm delta mu top k.val) =
      ∑ k : Fin (n + 1), topPieriKernelTerm delta mu top k := by
    apply Finset.sum_bij_ne_zero (fun k _ _ => k.val)
    · intro k _ _
      exact Finset.mem_univ _
    · intro a _ _ b _ _ hab
      exact Subtype.ext hab
    · intro k _ hk
      have hcan : top.CanRaise k := by
        by_contra h
        exact hk (topPieriKernelTerm_eq_zero_of_not_canRaise delta mu top hi k h)
      have hinc : Interlaces mu.val (top.raise k hcan).val := by
        by_contra h
        exact hk (topPieriKernelTerm_eq_zero_of_not_interlaces delta mu top hi k hcan h)
      exact ⟨⟨k, hcan, hinc⟩, Finset.mem_univ _, hk, rfl⟩
    · intro k _ _
      rfl
  calc
    _ = ∑ k : TopRaiseIndex mu top,
        branchingProduct delta mu.val top.val * topPieriKernelTerm delta mu top k.val := by
      apply Finset.sum_congr rfl
      intro k _
      exact source_top_pieri_coefficient_identity hd mu top k.val k.property.1 hi k.interlaces
    _ = _ := by rw [← Finset.mul_sum, heq]

end CBetaE

end
