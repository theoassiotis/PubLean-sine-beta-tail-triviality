/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceCoordinates
public import CBetaE.VandermondeScaling

/-! # Ordered positive vectors with a prescribed sum -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

def traceOrder {m : ℕ} (ascending : Bool) (z : Fin m → ℝ) : Prop :=
  if ascending then StrictMono z else StrictAnti z

def orderedTraceRegion (ascending : Bool) (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, 0 < traceRow s t i) ∧ traceOrder ascending (traceRow s t)}

theorem traceRow_positive_iff {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    (∀ i, 0 < traceRow s t i) ↔ t ∈ positiveSimplex n s := by
  simp only [Fin.forall_fin_succ, traceRow_zero, traceRow_succ,
    positiveSimplex, mem_ofPred_eq, sub_pos]
  exact and_comm

theorem orderedTraceRegion_subset_simplex (ascending : Bool) (n : ℕ) (s : ℝ) :
    orderedTraceRegion ascending n s ⊆ positiveSimplex n s :=
  fun t ht => (traceRow_positive_iff s t).mp ht.1

theorem continuous_traceRow (n : ℕ) : Continuous (fun p : ℝ × (Fin n → ℝ) => traceRow p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst.sub (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd)
  · exact (continuous_apply j).comp continuous_snd

theorem isOpen_orderedTraceRegion (ascending : Bool) (n : ℕ) (s : ℝ) :
    IsOpen (orderedTraceRegion ascending n s) := by
  have he (i : Fin (n + 1)) : Continuous (fun t : Fin n → ℝ => traceRow s t i) :=
    (continuous_apply i).comp ((continuous_traceRow n).comp (continuous_const.prodMk continuous_id))
  have hp : IsOpen {t : Fin n → ℝ | ∀ i, 0 < traceRow s t i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (he i)
  change IsOpen ({t : Fin n → ℝ | ∀ i, 0 < traceRow s t i} ∩ {t | traceOrder ascending (traceRow s t)})
  apply hp.inter
  cases ascending <;> change IsOpen {t : Fin n → ℝ | ∀ i j, i < j → _}
  all_goals
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _hij
    exact isOpen_lt (he _) (he _)

/-- Normalising a positive row gives a free-coordinate point of the simplex,
without requiring a closed formula for the sum of its entries. -/
theorem traceRow_normalise {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    traceRow 1 (fun i : Fin n => w i.succ / ∑ j, w j) = fun i => w i / ∑ j, w j := by
  have hS : 0 < ∑ j, w j := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp only [traceRow_zero, ← Finset.sum_div]
  field_simp [hS.ne']
  rw [Fin.sum_univ_succ]
  ring

theorem orderedTraceRegion_one_nonempty (ascending : Bool) (n : ℕ) :
    (orderedTraceRegion ascending n 1).Nonempty := by
  cases ascending with
  | false =>
    let w : Fin (n + 1) → ℝ := fun i => ((n : ℝ) + 1) - i.val
    have hw (i : Fin (n + 1)) : 0 < w i := by
      have hi : (i.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i.isLt
      exact sub_pos.mpr hi
    have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    refine ⟨fun i => w i.succ / ∑ j, w j, ?_⟩
    rw [orderedTraceRegion, mem_ofPred_eq, traceRow_normalise w hw]
    refine ⟨fun i => div_pos (hw i) hS, ?_⟩
    intro i j hij
    apply (div_lt_div_iff_of_pos_right hS).mpr
    change ((n : ℝ) + 1) - j.val < ((n : ℝ) + 1) - i.val
    exact sub_lt_sub_left (by exact_mod_cast hij) _
  | true =>
    let w : Fin (n + 1) → ℝ := fun i => (i.val : ℝ) + 1
    have hw (i : Fin (n + 1)) : 0 < w i := by dsimp [w]; positivity
    have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    refine ⟨fun i => w i.succ / ∑ j, w j, ?_⟩
    rw [orderedTraceRegion, mem_ofPred_eq, traceRow_normalise w hw]
    refine ⟨fun i => div_pos (hw i) hS, ?_⟩
    intro i j hij
    apply (div_lt_div_iff_of_pos_right hS).mpr
    change (i.val : ℝ) + 1 < (j.val : ℝ) + 1
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    linarith

end CBetaE

end
