/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignaturePadding
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-! # Source signatures, finite Young diagrams and partitions

Trailing zeros are retained in signatures and omitted by Young diagrams. The
bounded-height diagram equivalence records exactly the information needed to
recover the source signature, including its zero padding.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

/-- The Young diagram with exactly the rows of the source signature. -/
def diagram {n : ℕ} (mu : Signature n) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn mu.val) mu.property.sortedGE_ofFn

@[simp] theorem mem_diagram {n : ℕ} (mu : Signature n) (i j : ℕ) :
    (i, j) ∈ mu.diagram ↔ ∃ hi : i < n, j < mu.val ⟨i, hi⟩ := by
  simp only [diagram, YoungDiagram.mem_ofRowLens, List.length_ofFn, List.getElem_ofFn]

@[simp] theorem diagram_rowLen {n : ℕ} (mu : Signature n) (i : Fin n) :
    mu.diagram.rowLen i.val = mu.val i := by
  simpa only [diagram, Fin.getElem_fin, List.getElem_ofFn] using
    (YoungDiagram.rowLen_ofRowLens (w := List.ofFn mu.val) (hw := mu.property.sortedGE_ofFn)
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩)

theorem diagram_height {n : ℕ} (mu : Signature n) (c : ℕ × ℕ) (hc : c ∈ mu.diagram) : c.1 < n :=
  ((mem_diagram mu c.1 c.2).mp hc).1

theorem diagram_rowLen_eq_zero {n : ℕ} (mu : Signature n) (i : ℕ) (hi : n ≤ i) :
    mu.diagram.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  have hmem : (i, 0) ∈ mu.diagram := YoungDiagram.mem_iff_lt_rowLen.mpr hp
  have hlt := mu.diagram_height (i, 0) hmem
  omega

/-- The diagram's number of cells is precisely the source row sum. -/
theorem card_diagram {n : ℕ} (mu : Signature n) : mu.diagram.card = rowSum mu.val := by
  have hf : ∀ c ∈ mu.diagram.cells, c.1 ∈ Finset.range n := by
    intro c hc
    exact Finset.mem_range.mpr (mu.diagram_height c hc)
  change mu.diagram.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise hf]
  calc
    _ = ∑ i ∈ Finset.range n, mu.diagram.rowLen i := by
      apply Finset.sum_congr rfl
      intro i _
      exact (YoungDiagram.rowLen_eq_card mu.diagram).symm
    _ = ∑ i : Fin n, mu.diagram.rowLen i.val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = rowSum mu.val := by
      apply Finset.sum_congr rfl
      intro i _
      exact mu.diagram_rowLen i

/-- The genuine partition of |mu| obtained by forgetting trailing zero rows. -/
def partition {n : ℕ} (mu : Signature n) : Nat.Partition (rowSum mu.val) :=
  mu.diagram.toPartition mu.card_diagram

@[simp] theorem ofPartition_partition {n : ℕ} (mu : Signature n) :
    YoungDiagram.ofPartition mu.partition = mu.diagram := by
  change YoungDiagram.ofPartition (mu.diagram.toPartition mu.card_diagram) = mu.diagram
  exact YoungDiagram.ofPartition_toPartition mu.card_diagram

/-- The fixed source length makes the diagram map injective despite omitted zero rows. -/
theorem diagram_injective (n : ℕ) : Function.Injective (diagram (n := n)) := by
  intro a b he
  apply Subtype.ext
  funext i
  have h := congrArg (fun d : YoungDiagram => d.rowLen i.val) he
  simpa only [diagram_rowLen] using h

@[simp] theorem diagram_snocZero {n : ℕ} (mu : Signature n) : mu.snocZero.diagram = mu.diagram := by
  apply YoungDiagram.ext
  ext c
  simp only [YoungDiagram.mem_cells]
  rcases c with ⟨i, j⟩
  rw [mem_diagram, mem_diagram]
  constructor
  · rintro ⟨hi, hj⟩
    by_cases h : i < n
    · refine ⟨h, ?_⟩
      have he : (⟨i, hi⟩ : Fin (n + 1)) = (⟨i, h⟩ : Fin n).castSucc := Fin.ext rfl
      simpa only [he, snocZero_castSucc] using hj
    · have he : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [he, snocZero_last] at hj
      omega
  · rintro ⟨hi, hj⟩
    refine ⟨by omega, ?_⟩
    have he : (⟨i, by omega⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := Fin.ext rfl
    simpa only [he, snocZero_castSucc] using hj

end Signature

/-- Young diagrams having no rows beyond the source signature length. -/
def HeightBoundedDiagram (n : ℕ) := {d : YoungDiagram // ∀ c ∈ d, c.1 < n}

/-- Restore all n source entries, including the omitted zero rows of a partition. -/
def signatureOfDiagram {n : ℕ} (d : HeightBoundedDiagram n) : Signature n :=
  ⟨fun i => d.val.rowLen i.val, fun _ _ h => d.val.rowLen_anti _ _ h⟩

/-- Exact equivalence: source signatures are bounded-height diagrams with zero padding restored. -/
def signatureDiagramEquiv (n : ℕ) : Signature n ≃ HeightBoundedDiagram n where
  toFun mu := ⟨mu.diagram, mu.diagram_height⟩
  invFun := signatureOfDiagram
  left_inv mu := by
    apply Subtype.ext
    funext i
    exact mu.diagram_rowLen i
  right_inv d := by
    apply Subtype.ext
    apply YoungDiagram.ext
    ext c
    simp only [YoungDiagram.mem_cells]
    rcases c with ⟨i, j⟩
    rw [Signature.mem_diagram]
    constructor
    · rintro ⟨hi, hj⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
    · intro hc
      exact ⟨d.property (i, j) hc, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩

end CBetaE

end
