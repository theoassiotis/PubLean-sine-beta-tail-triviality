/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignaturePartitions

/-! # Conjugating source signatures inside finite rectangles

The width hypothesis ensures that no transposed rows are truncated. The
operation agrees with Young-diagram transposition and partition conjugation.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

/-- Transpose a signature of width at most m, padded to exactly m entries. -/
def conjugateIn {n : ℕ} (mu : Signature n) (m : ℕ) (_hw : ∀ i, mu.val i ≤ m) : Signature m :=
  ⟨fun j => mu.diagram.colLen j.val, fun _ _ h => mu.diagram.colLen_anti _ _ h⟩

/-- The width condition ensures that this is the entire transposed diagram. -/
theorem diagram_conjugateIn {n : ℕ} (mu : Signature n) (m : ℕ) (hw : ∀ i, mu.val i ≤ m) :
    (mu.conjugateIn m hw).diagram = mu.diagram.transpose := by
  apply YoungDiagram.ext
  ext c
  simp only [YoungDiagram.mem_cells]
  rcases c with ⟨i, j⟩
  rw [mem_diagram, YoungDiagram.mem_transpose]
  change (∃ hi : i < m, j < mu.diagram.colLen i) ↔ (j, i) ∈ mu.diagram
  constructor
  · rintro ⟨_, hj⟩
    exact YoungDiagram.mem_iff_lt_colLen.mpr hj
  · intro hc
    obtain ⟨hj, hi⟩ := (mem_diagram mu j i).mp hc
    exact ⟨hi.trans_le (hw ⟨j, hj⟩), YoungDiagram.mem_iff_lt_colLen.mp hc⟩

/-- The conjugate fits in the transposed rectangle. -/
theorem conjugateIn_le {n : ℕ} (mu : Signature n) (m : ℕ) (hw : ∀ i, mu.val i ≤ m) (j : Fin m) :
    (mu.conjugateIn m hw).val j ≤ n := by
  change mu.diagram.colLen j.val ≤ n
  by_contra h
  have hm : (n, j.val) ∈ mu.diagram := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hn := mu.diagram_height (n, j.val) hm
  omega

/-- Exact involutivity, including all restored trailing zeros. -/
theorem conjugateIn_conjugateIn {n : ℕ} (mu : Signature n) (m : ℕ) (hw : ∀ i, mu.val i ≤ m) :
    (mu.conjugateIn m hw).conjugateIn n (mu.conjugateIn_le m hw) = mu := by
  apply diagram_injective n
  rw [diagram_conjugateIn, diagram_conjugateIn, YoungDiagram.transpose_transpose]

theorem rowSum_conjugateIn {n : ℕ} (mu : Signature n) (m : ℕ) (hw : ∀ i, mu.val i ≤ m) :
    rowSum (mu.conjugateIn m hw).val = rowSum mu.val := by
  rw [← card_diagram, diagram_conjugateIn, YoungDiagram.card_transpose, card_diagram]

/-- The partition obtained from a conjugate signature has the conjugate partition's diagram. -/
theorem ofPartition_partition_conjugateIn {n : ℕ} (mu : Signature n) (m : ℕ) (hw : ∀ i, mu.val i ≤ m) :
    YoungDiagram.ofPartition (mu.conjugateIn m hw).partition =
      YoungDiagram.ofPartition mu.partition.conjugate := by
  rw [ofPartition_partition, diagram_conjugateIn]
  simp only [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition, ofPartition_partition]

end Signature

theorem rectangularSignature_le (N m : ℕ) (i : Fin (2 * m)) : (rectangularSignature N m).val i ≤ N := by
  change (if i.val < m then N else 0) ≤ N
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem mem_diagram_constantSignature (n L i j : ℕ) :
    (i, j) ∈ (constantSignature n L).diagram ↔ i < n ∧ j < L := by
  rw [Signature.mem_diagram]
  change (∃ hi : i < n, j < L) ↔ _
  simp only [exists_prop]

theorem mem_diagram_rectangularSignature (N m i j : ℕ) :
    (i, j) ∈ (rectangularSignature N m).diagram ↔ i < m ∧ j < N := by
  rw [Signature.mem_diagram]
  change (∃ hi : i < 2 * m, j < if i < m then N else 0) ↔ _
  constructor
  · rintro ⟨hi, hj⟩
    by_cases h : i < m
    · exact ⟨h, by simpa only [ite_eq_left h] using hj⟩
    · rw [ite_eq_right h] at hj
      omega
  · rintro ⟨hi, hj⟩
    exact ⟨by omega, by simpa only [ite_eq_left hi] using hj⟩

/-- The rectangular shape appearing in the source dual-Cauchy specialisation. -/
theorem conjugateIn_rectangularSignature (N m : ℕ) :
    (rectangularSignature N m).conjugateIn N (rectangularSignature_le N m) = constantSignature N m := by
  apply Signature.diagram_injective N
  rw [Signature.diagram_conjugateIn]
  apply YoungDiagram.ext
  ext c
  rcases c with ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    mem_diagram_rectangularSignature, mem_diagram_constantSignature, and_comm]

end CBetaE

end
