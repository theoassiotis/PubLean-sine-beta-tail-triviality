/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignatureConjugation
public import CBetaE.PieriStripHooks

/-! # Exact column blocks of a vertical strip and conjugate interlacing -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

theorem lt_colLen_iff {n : ℕ} (top : Signature n) (i : Fin n) (j : ℕ) :
    i.val < top.diagram.colLen j ↔ j < top.val i := by
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_diagram]
  constructor
  · rintro ⟨hi, hj⟩
    exact hj
  · intro hj
    exact ⟨i.isLt, hj⟩

theorem colLen_le_rank {n : ℕ} (top : Signature n) (j : ℕ) : top.diagram.colLen j ≤ n := by
  by_contra h
  have hm : (n, j) ∈ top.diagram := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have := top.diagram_height (n, j) hm
  omega

theorem colLen_le_of_row_imp {n : ℕ} (a b : Signature n) (j k : ℕ)
    (h : ∀ i, j < a.val i → k < b.val i) : a.diagram.colLen j ≤ b.diagram.colLen k := by
  by_contra hn
  have ha := a.colLen_le_rank j
  let i : Fin n := ⟨b.diagram.colLen k, by omega⟩
  have hi : i.val < a.diagram.colLen j := by dsimp only [i]; omega
  have hb := (b.lt_colLen_iff i k).mpr (h i ((a.lt_colLen_iff i j).mp hi))
  exact (lt_irrefl (b.diagram.colLen k)) hb

theorem colLen_le_raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (j : ℕ) :
    top.diagram.colLen j ≤ (top.raiseSet s hs).diagram.colLen j := by
  apply colLen_le_of_row_imp
  intro i hi
  change j < top.val i + _
  omega

theorem colLen_raiseSet_succ_le {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (j : ℕ) :
    (top.raiseSet s hs).diagram.colLen (j + 1) ≤ top.diagram.colLen j := by
  apply colLen_le_of_row_imp
  intro i hi
  change j + 1 < top.val i + (if i ∈ s then 1 else 0) at hi
  split_ifs at hi <;> omega

theorem raiseSet_width {n m : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (hw : ∀ i, top.val i ≤ m) :
    ∀ i, (top.raiseSet s hs).val i ≤ m + 1 := by
  intro i
  change top.val i + (if i ∈ s then 1 else 0) ≤ m + 1
  have := hw i
  split_ifs <;> omega

/-- A vertical strip becomes the exact interlacing pair used in branching,
with all trailing zeros restored to the prescribed lengths. -/
theorem interlaces_conjugate_raiseSet {n m : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (hw : ∀ i, top.val i ≤ m) :
    Interlaces (top.conjugateIn m hw).val
      ((top.raiseSet s hs).conjugateIn (m + 1) (top.raiseSet_width s hs hw)).val := by
  intro j
  exact ⟨top.colLen_raiseSet_succ_le s hs j.val, top.colLen_le_raiseSet s hs j.val⟩

/-- Selected rows of part i are a literal interval of row indices between
the old and new column heights. -/
theorem selected_block_iff {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (i : ℕ) (q : Fin n) :
    (q ∈ s ∧ top.val q = i) ↔
      top.diagram.colLen i ≤ q.val ∧ q.val < (top.raiseSet s hs).diagram.colLen i := by
  constructor
  · rintro ⟨hq, he⟩
    constructor
    · by_contra hn
      have := (top.lt_colLen_iff q i).mp (lt_of_not_ge hn)
      omega
    · apply ((top.raiseSet s hs).lt_colLen_iff q i).mpr
      change i < top.val q + (if q ∈ s then 1 else 0)
      simp only [hq, ite_true, he]
      omega
  · rintro ⟨hb, ha⟩
    have hlo : top.val q ≤ i := by
      by_contra hn
      have := (top.lt_colLen_iff q i).mpr (lt_of_not_ge hn)
      omega
    have hhi := ((top.raiseSet s hs).lt_colLen_iff q i).mp ha
    change i < top.val q + (if q ∈ s then 1 else 0) at hhi
    by_cases hq : q ∈ s
    · rw [ite_eq_left hq] at hhi
      exact ⟨hq, by omega⟩
    · rw [ite_eq_right hq] at hhi
      omega

/-- Unselected rows of positive part j+1 occupy the complementary interval. -/
theorem unselected_block_iff {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) (j : ℕ) (p : Fin n) :
    (p ∉ s ∧ top.val p = j + 1) ↔
      (top.raiseSet s hs).diagram.colLen (j + 1) ≤ p.val ∧ p.val < top.diagram.colLen j := by
  constructor
  · rintro ⟨hp, he⟩
    constructor
    · by_contra hn
      have hh := ((top.raiseSet s hs).lt_colLen_iff p (j + 1)).mp (lt_of_not_ge hn)
      change j + 1 < top.val p + (if p ∈ s then 1 else 0) at hh
      rw [ite_eq_right hp, he] at hh
      omega
    · exact (top.lt_colLen_iff p j).mpr (by omega)
  · rintro ⟨hd, hc⟩
    have hlo := (top.lt_colLen_iff p j).mp hc
    have hhi : (top.raiseSet s hs).val p ≤ j + 1 := by
      by_contra hn
      have := ((top.raiseSet s hs).lt_colLen_iff p (j + 1)).mpr (lt_of_not_ge hn)
      omega
    change top.val p + (if p ∈ s then 1 else 0) ≤ j + 1 at hhi
    by_cases hp : p ∈ s
    · rw [ite_eq_left hp] at hhi
      omega
    · rw [ite_eq_right hp] at hhi
      exact ⟨hp, by omega⟩

theorem part_lt_of_crossed_strip {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) {p q : Fin n} (hpq : p < q) (hp : p ∉ s) (hq : q ∈ s) :
    top.val q < top.val p := by
  have h := hs hpq.le
  simpa only [hp, hq, ite_true, ite_false, Nat.add_zero, Nat.succ_le_iff] using h

end Signature

theorem prod_fin_interval {R : Type*} [CommMonoid R] {n : ℕ} (f : ℕ → R)
    (d c : ℕ) (hc : c ≤ n) :
    (∏ p : Fin n with d ≤ p.val ∧ p.val < c, f p.val) = ∏ p ∈ Ico d c, f p := by
  apply prod_bij (fun p _ => p.val)
  · intro p hp
    exact mem_Ico.mpr (mem_filter.mp hp).2
  · intro p _ q _ he
    exact Fin.ext he
  · intro p hp
    have := mem_Ico.mp hp
    exact ⟨⟨p, by omega⟩, mem_filter.mpr ⟨mem_univ _, this⟩, rfl⟩
  · intro _ _
    rfl

end CBetaE

end
