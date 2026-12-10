/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.StripPieriIndices
public import Mathlib.Order.Interval.Finset.Fin

/-! # A triangular order for first-column Pieri induction -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

/-- The rows occupied by the first column. -/
def columnSupport {n : ℕ} (top : Signature n) : Finset (Fin n) :=
  univ.filter (fun i => 0 < top.val i)

@[simp] theorem mem_columnSupport {n : ℕ} (top : Signature n) (i : Fin n) :
    i ∈ top.columnSupport ↔ 0 < top.val i := by simp [columnSupport]

/-- Remove the first column, using truncated subtraction at empty rows. -/
def columnPredecessor {n : ℕ} (top : Signature n) : Signature n :=
  ⟨fun i => top.val i - 1, fun _ _ hij => Nat.sub_le_sub_right (top.property hij) 1⟩

theorem columnPredecessor_add {n : ℕ} (top : Signature n) (i : Fin n) :
    top.columnPredecessor.val i + (if i ∈ top.columnSupport then 1 else 0) = top.val i := by
  change top.val i - 1 + (if i ∈ top.columnSupport then 1 else 0) = top.val i
  by_cases h : 0 < top.val i <;> simp only [mem_columnSupport, h, ite_true, ite_false] <;> omega

theorem columnPredecessor_canRaise {n : ℕ} (top : Signature n) :
    top.columnPredecessor.CanRaiseSet top.columnSupport := by
  intro i j hij
  simpa only [columnPredecessor_add] using top.property hij

def columnStrip {n : ℕ} (top : Signature n) :
    top.columnPredecessor.StripIndex top.columnSupport.card :=
  ⟨top.columnSupport, rfl, top.columnPredecessor_canRaise⟩

@[simp] theorem raised_columnStrip {n : ℕ} (top : Signature n) : top.columnStrip.raised = top := by
  apply Subtype.ext
  funext i
  exact top.columnPredecessor_add i

theorem columnSupport_initial {n : ℕ} (top : Signature n) {i j : Fin n}
    (hij : i ≤ j) (hj : j ∈ top.columnSupport) : i ∈ top.columnSupport :=
  (top.mem_columnSupport i).mpr (lt_of_lt_of_le ((top.mem_columnSupport j).mp hj) (top.property hij))

theorem index_lt_columnSupport_card {n : ℕ} (top : Signature n) {i : Fin n}
    (hi : i ∈ top.columnSupport) : i.val < top.columnSupport.card := by
  have hsub : Iic i ⊆ top.columnSupport := fun _ hj => top.columnSupport_initial (mem_Iic.mp hj) hi
  have h := card_le_card hsub
  rw [Fin.card_Iic] at h
  omega

theorem columnSupport_card_le_index {n : ℕ} (top : Signature n) {i : Fin n}
    (hi : i ∉ top.columnSupport) : top.columnSupport.card ≤ i.val := by
  have hsub : top.columnSupport ⊆ Iio i := by
    intro j hj
    apply mem_Iio.mpr
    by_contra h
    exact hi (top.columnSupport_initial (le_of_not_gt h) hj)
  have h := card_le_card hsub
  simpa only [Fin.card_Iio] using h

/-- Positive, strictly decreasing row weights make the first column the unique
maximal strip of its size. -/
def pieriWeight {n : ℕ} (top : Signature n) : ℕ := ∑ i, (n - i.val) * top.val i

theorem pieriWeight_raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) :
    (top.raiseSet s hs).pieriWeight = top.pieriWeight + ∑ i ∈ s, (n - i.val) := by
  simp only [pieriWeight, raiseSet_val, Nat.mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  simp

theorem columnSupport_weight_max {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hcard : s.card = top.columnSupport.card) (hne : s ≠ top.columnSupport) :
    (∑ i ∈ s, (n - i.val)) < ∑ i ∈ top.columnSupport, (n - i.val) := by
  let a := top.columnSupport \ s
  let b := s \ top.columnSupport
  have hc : a.card = b.card := card_sdiff_comm hcard.symm
  have ha : 0 < a.card := by
    apply card_pos.mpr
    by_contra h
    have hsub : top.columnSupport ⊆ s := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
    exact hne ((eq_of_subset_of_card_le hsub (by omega)).symm)
  have hr : top.columnSupport.card ≤ n := by
    simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ top.columnSupport)
  have hlow : a.card * (n - top.columnSupport.card + 1) ≤ ∑ i ∈ a, (n - i.val) := by
    calc
      _ = ∑ _i ∈ a, (n - top.columnSupport.card + 1) := by simp
      _ ≤ _ := sum_le_sum fun i hi => by
        have h := top.index_lt_columnSupport_card (mem_sdiff.mp hi).1
        omega
  have hupp : (∑ i ∈ b, (n - i.val)) ≤ b.card * (n - top.columnSupport.card) := by
    calc
      _ ≤ ∑ _i ∈ b, (n - top.columnSupport.card) := sum_le_sum fun i hi => by
        have h := top.columnSupport_card_le_index (mem_sdiff.mp hi).2
        omega
      _ = _ := by simp
  have hs := sum_sdiff (inter_subset_left : s ∩ top.columnSupport ⊆ s) (f := fun i : Fin n => n - i.val)
  have ht := sum_sdiff (inter_subset_left : top.columnSupport ∩ s ⊆ top.columnSupport)
    (f := fun i : Fin n => n - i.val)
  have hsa : s \ (s ∩ top.columnSupport) = b := by ext i; simp only [b, mem_sdiff, mem_inter]; tauto
  have hta : top.columnSupport \ (top.columnSupport ∩ s) = a := by
    ext i; simp only [a, mem_sdiff, mem_inter]; tauto
  rw [hsa] at hs
  rw [hta, inter_comm] at ht
  rw [hc, Nat.mul_add, Nat.mul_one] at hlow
  omega

theorem columnPredecessor_weight_lt {n : ℕ} (top : Signature n)
    (hne : top.columnSupport.Nonempty) : top.columnPredecessor.pieriWeight < top.pieriWeight := by
  have he := pieriWeight_raiseSet top.columnPredecessor top.columnSupport top.columnPredecessor_canRaise
  have hra : top.columnPredecessor.raiseSet top.columnSupport top.columnPredecessor_canRaise = top :=
    top.raised_columnStrip
  rw [hra] at he
  have hp : 0 < ∑ i ∈ top.columnSupport, (n - i.val) := by
    obtain ⟨i, hi⟩ := hne
    exact sum_pos' (fun j _ => Nat.zero_le _) ⟨i, hi, by omega⟩
  omega

theorem other_columnStrip_weight_lt {n : ℕ} (top : Signature n)
    (s : top.columnPredecessor.StripIndex top.columnSupport.card) (hne : s ≠ top.columnStrip) :
    s.raised.pieriWeight < top.pieriWeight := by
  have hv : s.val ≠ top.columnSupport := fun h => hne (Subtype.ext h)
  have hw := top.columnSupport_weight_max s.val s.property.1 hv
  have hs := pieriWeight_raiseSet top.columnPredecessor s.val s.property.2
  have ht := pieriWeight_raiseSet top.columnPredecessor top.columnSupport top.columnPredecessor_canRaise
  change s.raised.pieriWeight = _ at hs
  change top.columnStrip.raised.pieriWeight = _ at ht
  rw [raised_columnStrip] at ht
  omega

theorem stripHookProduct_columnSupport {n : ℕ} (delta : ℝ) (top : Signature n) :
    stripHookProduct delta top.columnPredecessor top.columnSupport = 1 := by
  apply prod_eq_one
  intro i _
  apply prod_eq_one
  intro j _
  have h : ¬ (i < j ∧ i ∉ top.columnSupport ∧ j ∈ top.columnSupport) :=
    fun h => h.2.1 (top.columnSupport_initial h.1.le h.2.2)
  exact ite_eq_right h

end Signature
end CBetaE

end
