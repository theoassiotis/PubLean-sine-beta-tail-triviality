/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerCoefficientBridge

/-! # The full lower-side source sum, including forbidden removals

A lower removal is admissible exactly when the part is strictly above the
top part immediately beneath it. At equality the rational kernel has a zero
cross factor, including at delta=1.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem lowerPieriKernelTerm_eq_zero_of_wall {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n)
    (hpart : mu.val k = top.val k.succ) : lowerPieriKernelTerm delta mu top k = 0 := by
  have hnode : signatureSpectralNode delta top k.succ - signatureSpectralNode delta mu k = 0 := by
    rw [signatureSpectralNode_cross_sub, hpart]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_self]
    ring
  dsimp only [lowerPieriKernelTerm]
  have hp : (∏ i : Fin (n + 1),
      (signatureSpectralNode delta top i - signatureSpectralNode delta mu k) /
        (signatureSpectralNode delta top i - signatureSpectralNode delta mu k + 1 - delta)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k.succ)
    rw [hnode, zero_div]
  rw [hp, mul_zero]

/-- All admissible source lower removals, with no dummy predecessor. -/
def LowerRemoveIndex {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :=
  {k : Fin n // top.val k.succ < mu.val k}

namespace LowerRemoveIndex

instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Finite (LowerRemoveIndex mu top) := by
  unfold LowerRemoveIndex
  infer_instance

noncomputable instance {n : ℕ} (mu : Signature n) (top : Signature (n + 1)) :
    Fintype (LowerRemoveIndex mu top) := Fintype.ofFinite _

/-- Remove the indicated box from the actual lower signature. -/
def lowered {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) : Signature n :=
  ⟨fun j => mu.val j - if j = k.val then 1 else 0, by
    intro a b hab
    by_cases ha : a = k.val
    · subst a
      by_cases hb : b = k.val
      · subst b
        exact le_refl _
      · have hlt : k.val < b := lt_of_le_of_ne hab (Ne.symm hb)
        have hidx : k.val.succ ≤ b.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Nat.succ_le_of_lt (show k.val.val < b.val from hlt)
        have hpart := (hi b).2.trans (top.property hidx)
        have hk := k.property
        simp only [hb, ite_true, ite_false, Nat.sub_zero]
        omega
    · have hpart := mu.property hab
      simp only [ha, ite_false, Nat.sub_zero]
      exact (Nat.sub_le _ _).trans hpart⟩

@[simp]
theorem lowered_val {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) (j : Fin n) :
    (k.lowered hi).val j = mu.val j - if j = k.val then 1 else 0 := rfl

theorem interlaces {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) :
    Interlaces (k.lowered hi).val top.val := by
  intro j
  constructor
  · by_cases hj : j = k.val
    · subst j
      have hk := k.property
      simp only [lowered_val, ite_true]
      omega
    · simpa only [lowered_val, hj, ite_false, Nat.sub_zero] using (hi j).1
  · exact (Nat.sub_le _ _).trans (hi j).2

theorem canRaise {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) :
    (k.lowered hi).CanRaise k.val := by
  intro j hj
  have hpart := mu.property hj.le
  have hk := k.property
  simp only [lowered_val, ne_of_lt hj, ite_true, ite_false, Nat.sub_zero]
  omega

theorem raise_lowered {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) :
    (k.lowered hi).raise k.val (k.canRaise hi) = mu := by
  apply Subtype.ext
  funext j
  by_cases hj : j = k.val
  · subst j
    have hk := k.property
    simp only [Signature.raise_val, lowered_val, ite_true]
    omega
  · simp only [Signature.raise_val, lowered_val, hj, ite_false, Nat.sub_zero, Nat.add_zero]

theorem rowSum_lowered {n : ℕ} {mu : Signature n} {top : Signature (n + 1)}
    (k : LowerRemoveIndex mu top) (hi : Interlaces mu.val top.val) :
    rowSum (k.lowered hi).val + 1 = rowSum mu.val := by
  have h := Signature.rowSum_raise (k.lowered hi) k.val (k.canRaise hi)
  rw [k.raise_lowered hi] at h
  exact h.symm

end LowerRemoveIndex

/-- The gap criterion includes every interlacing single-box predecessor. -/
theorem exists_lower_predecessor_iff {n : ℕ} (mu : Signature n) (top : Signature (n + 1))
    (hi : Interlaces mu.val top.val) (k : Fin n) :
    (∃ nu : Signature n, ∃ hk : nu.CanRaise k,
      Interlaces nu.val top.val ∧ nu.raise k hk = mu) ↔ top.val k.succ < mu.val k := by
  constructor
  · rintro ⟨nu, hk, hnu, he⟩
    have hp := congrArg (fun s : Signature n => s.val k) he
    simp only [Signature.raise_val, ite_true] at hp
    have hbound := (hnu k).1
    omega
  · intro hk
    let a : LowerRemoveIndex mu top := ⟨k, hk⟩
    exact ⟨a.lowered hi, a.canRaise hi, a.interlaces hi, a.raise_lowered hi⟩

theorem lowerPieriKernelTerm_pos_of_valid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : LowerRemoveIndex mu top) : 0 < lowerPieriKernelTerm delta mu top k.val := by
  have h := source_lower_pieri_coefficient_identity hd (k.lowered hi) top k.val (k.canRaise hi)
    (k.interlaces hi) (by rw [k.raise_lowered hi]; exact hi)
  rw [k.raise_lowered hi] at h
  have hp : 0 < oneBoxHookProduct delta (k.lowered hi) k.val *
      branchingProduct delta (k.lowered hi).val top.val :=
    mul_pos (oneBoxHookProduct_pos hd (k.lowered hi) k.val (k.canRaise hi))
      (branchingProduct_pos hd (k.lowered hi).property (k.interlaces hi))
  rw [h] at hp
  exact (mul_pos_iff_of_pos_left (branchingProduct_pos hd mu.property hi)).mp hp

/-- The entire valid domain is captured by the single strict source gap. -/
theorem lowerPieriKernelTerm_pos_iff {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (k : Fin n) :
    0 < lowerPieriKernelTerm delta mu top k ↔ top.val k.succ < mu.val k := by
  constructor
  · intro hp
    by_contra h
    have he : mu.val k = top.val k.succ := le_antisymm (le_of_not_gt h) (hi k).1
    rw [lowerPieriKernelTerm_eq_zero_of_wall delta mu top k he] at hp
    exact lt_irrefl _ hp
  · intro hk
    exact lowerPieriKernelTerm_pos_of_valid hd mu top hi ⟨k, hk⟩

/-- The complete predecessor source sum equals the all-index lower kernel sum. -/
theorem source_lower_pieri_sum_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (∑ k : LowerRemoveIndex mu top, oneBoxHookProduct delta (k.lowered hi) k.val *
      branchingProduct delta (k.lowered hi).val top.val) =
      branchingProduct delta mu.val top.val * ∑ k : Fin n, lowerPieriKernelTerm delta mu top k := by
  have heq : (∑ k : LowerRemoveIndex mu top, lowerPieriKernelTerm delta mu top k.val) =
      ∑ k : Fin n, lowerPieriKernelTerm delta mu top k := by
    apply Finset.sum_bij_ne_zero (fun k _ _ => k.val)
    · intro k _ _
      exact Finset.mem_univ _
    · intro a _ _ b _ _ hab
      exact Subtype.ext hab
    · intro k _ hk
      have hgap : top.val k.succ < mu.val k := by
        by_contra h
        have he : mu.val k = top.val k.succ := le_antisymm (le_of_not_gt h) (hi k).1
        exact hk (lowerPieriKernelTerm_eq_zero_of_wall delta mu top k he)
      exact ⟨⟨k, hgap⟩, Finset.mem_univ _, hk, rfl⟩
    · intro k _ _
      rfl
  calc
    _ = ∑ k : LowerRemoveIndex mu top,
        branchingProduct delta mu.val top.val * lowerPieriKernelTerm delta mu top k.val := by
      apply Finset.sum_congr rfl
      intro k _
      have h := source_lower_pieri_coefficient_identity hd (k.lowered hi) top k.val (k.canRaise hi)
        (k.interlaces hi) (by rw [k.raise_lowered hi]; exact hi)
      rwa [k.raise_lowered hi] at h
    _ = _ := by rw [← Finset.mul_sum, heq]

end CBetaE

end
