/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ConjugateStripGeometry
public import CBetaE.ReciprocalHookRectangle

/-! # Regrouping the actual strip coefficient by pairs of constant-part blocks -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem stripHookProduct_eq_partBlocks {n m : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) (hs : top.CanRaiseSet s) (hw : ∀ p, top.val p ≤ m) :
    stripHookProduct delta top s =
      ∏ i ∈ range m, ∏ j ∈ range m, if i ≤ j then
        ∏ p : Fin n with p ∉ s ∧ top.val p = j + 1,
          ∏ q : Fin n with q ∈ s ∧ top.val q = i,
            hookGapFactor delta ((j - i + 1 : ℕ) + delta * ((q.val : ℝ) - p.val))
        else 1 := by
  let pairs : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ∉ s ∧ pq.2 ∈ s)
  let g : Fin n × Fin n → ℕ × ℕ := fun pq => (top.val pq.2, top.val pq.1 - 1)
  let f : Fin n × Fin n → ℝ := fun pq =>
    hookGapFactor delta (signatureSpectralNode delta top pq.1 - signatureSpectralNode delta top pq.2)
  have hmap : ∀ pq ∈ pairs, g pq ∈ range m ×ˢ range m := by
    intro pq hpq
    have hp := (mem_filter.mp hpq).2
    have hlt := top.part_lt_of_crossed_strip s hs hp.1 hp.2.1 hp.2.2
    have hbound := hw pq.1
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [g]; omega),
      mem_range.mpr (by dsimp only [g]; omega)⟩
  have hstart : stripHookProduct delta top s = ∏ pq ∈ pairs, f pq := by
    simp only [pairs, prod_filter, prod_product, f]
    rfl
  rw [hstart, ← prod_fiberwise_of_maps_to hmap f, prod_product]
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij]
    have hfiber : pairs.filter (fun pq => g pq = (i, j)) =
        (univ.filter (fun p : Fin n => p ∉ s ∧ top.val p = j + 1)) ×ˢ
          (univ.filter (fun q : Fin n => q ∈ s ∧ top.val q = i)) := by
      ext pq
      rcases pq with ⟨p, q⟩
      simp only [pairs, g, mem_filter, mem_product, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hpq, hp, hq⟩, hqi, hpj⟩
        have hlt := top.part_lt_of_crossed_strip s hs hpq hp hq
        exact ⟨⟨hp, by omega⟩, hq, hqi⟩
      · rintro ⟨⟨hp, hpj⟩, hq, hqi⟩
        have hpq : p < q := by
          by_contra hn
          have hanti := top.property (le_of_not_gt hn)
          omega
        exact ⟨⟨hpq, hp, hq⟩, hqi, by omega⟩
    rw [hfiber, prod_product]
    apply prod_congr rfl
    intro p hp
    apply prod_congr rfl
    intro q hq
    have hpj := (mem_filter.mp hp).2.2
    have hqi := (mem_filter.mp hq).2.2
    dsimp only [f]
    rw [signatureSpectralNode_sub, hpj, hqi]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hij]
    congr 1
    ring
  · rw [ite_eq_right hij]
    apply prod_eq_one
    intro pq hpq
    have hp := (mem_filter.mp (mem_filter.mp hpq).1).2
    have he := (mem_filter.mp hpq).2
    have hlt := top.part_lt_of_crossed_strip s hs hp.1 hp.2.1 hp.2.2
    have he' : top.val pq.2 = i ∧ top.val pq.1 - 1 = j := Prod.mk.inj he
    omega

theorem strip_partBlock_eq_hookRectangle {n : ℕ} (delta : ℝ) (top : Signature n)
    (s : Finset (Fin n)) (hs : top.CanRaiseSet s) (i j : ℕ) :
    (∏ p : Fin n with p ∉ s ∧ top.val p = j + 1,
      ∏ q : Fin n with q ∈ s ∧ top.val q = i,
        hookGapFactor delta ((j - i + 1 : ℕ) + delta * ((q.val : ℝ) - p.val))) =
      ∏ p ∈ Ico ((top.raiseSet s hs).diagram.colLen (j + 1)) (top.diagram.colLen j),
        ∏ q ∈ Ico (top.diagram.colLen i) ((top.raiseSet s hs).diagram.colLen i),
          hookGapFactor delta ((j - i + 1 : ℕ) + delta * ((q : ℝ) - p)) := by
  have hp : univ.filter (fun p : Fin n => p ∉ s ∧ top.val p = j + 1) =
      univ.filter (fun p => (top.raiseSet s hs).diagram.colLen (j + 1) ≤ p.val ∧
        p.val < top.diagram.colLen j) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, top.unselected_block_iff s hs j p]
  have hq : univ.filter (fun q : Fin n => q ∈ s ∧ top.val q = i) =
      univ.filter (fun q => top.diagram.colLen i ≤ q.val ∧
        q.val < (top.raiseSet s hs).diagram.colLen i) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, top.selected_block_iff s hs i q]
  rw [hp]
  simp_rw [hq]
  have hinner (p : Fin n) := prod_fin_interval
    (fun q => hookGapFactor delta ((j - i + 1 : ℕ) + delta * ((q : ℝ) - p.val)))
    (top.diagram.colLen i) ((top.raiseSet s hs).diagram.colLen i)
    ((top.raiseSet s hs).colLen_le_rank i)
  simp_rw [hinner]
  exact prod_fin_interval (fun p =>
    ∏ q ∈ Ico (top.diagram.colLen i) ((top.raiseSet s hs).diagram.colLen i),
      hookGapFactor delta ((j - i + 1 : ℕ) + delta * ((q : ℝ) - p)))
    _ _ (top.colLen_le_rank j)

end CBetaE

end
