/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayDensityDisintegration

/-! # Null boundaries of ordered chambers in affine coordinates -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

/-- The weak ordered chamber printed in the paper. -/
def closedOrderedUnitRegion (m : ℕ) : Set (Fin m → ℝ) :=
  {z | Antitone z ∧ ∀ i, 0 ≤ z i ∧ z i ≤ 1}

abbrev OrderedGapIndex (m : ℕ) := Fin m ⊕ (Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2})

noncomputable def orderedGap {T : Type*} {m : ℕ} (top : (T → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) :
    OrderedGapIndex m → ((T → ℝ) →ᵃ[ℝ] ℝ)
  | .inl i => (AffineMap.proj i).comp top
  | .inr (.inl i) => AffineMap.const ℝ (T → ℝ) 1 - (AffineMap.proj i).comp top
  | .inr (.inr p) => (AffineMap.proj p.val.1).comp top - (AffineMap.proj p.val.2).comp top

theorem orderedUnitRegion_iff_gaps {T : Type*} {m : ℕ}
    (top : (T → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (t : T → ℝ) :
    top t ∈ orderedUnitRegion m ↔ ∀ i, 0 < orderedGap top i t := by
  constructor
  · rintro ⟨hs, hb⟩ (i | (i | p))
    · exact (hb i).1
    · exact sub_pos.mpr (hb i).2
    · exact sub_pos.mpr (hs p.property)
  · intro h
    exact ⟨(fun i j hij => sub_pos.mp (h (.inr (.inr ⟨(i, j), hij⟩)))),
      fun i => ⟨h (.inl i), sub_pos.mp (h (.inr (.inl i)))⟩⟩

theorem closedOrderedUnitRegion_iff_gaps {T : Type*} {m : ℕ}
    (top : (T → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (t : T → ℝ) :
    top t ∈ closedOrderedUnitRegion m ↔ ∀ i, 0 ≤ orderedGap top i t := by
  constructor
  · rintro ⟨hs, hb⟩ (i | (i | p))
    · exact (hb i).1
    · exact sub_nonneg.mpr (hb i).2
    · exact sub_nonneg.mpr (hs p.property.le)
  · intro h
    refine ⟨?_, fun i => ⟨h (.inl i), sub_nonneg.mp (h (.inr (.inl i)))⟩⟩
    intro i j hij
    rcases hij.eq_or_lt with he | hl
    · rw [he]
    · exact sub_nonneg.mp (h (.inr (.inr ⟨(i, j), hl⟩)))

/-- An affine chart meeting the strict chamber has only a null collision and
endpoint boundary. This applies also to the constrained k=2 middle-row chart. -/
theorem affine_orderedRegion_ae_eq {T : Type*} [Fintype T] {m : ℕ}
    (top : (T → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hinterior : ∃ t, top t ∈ orderedUnitRegion m) :
    {t | top t ∈ closedOrderedUnitRegion m} =ᵐ[volume] {t | top t ∈ orderedUnitRegion m} := by
  have hnull (i : OrderedGapIndex m) : volume {t | orderedGap top i t = 0} = 0 := by
    let s : AffineSubspace ℝ (T → ℝ) := ({0} : AffineSubspace ℝ ℝ).comap (orderedGap top i)
    have hs : s ≠ ⊤ := by
      intro he
      obtain ⟨t, ht⟩ := hinterior
      have hm : t ∈ s := by rw [he]; trivial
      have hz : orderedGap top i t = 0 := by simpa [s] using hm
      have hp := (orderedUnitRegion_iff_gaps top t).mp ht i
      linarith
    have he : (s : Set (T → ℝ)) = {t | orderedGap top i t = 0} := by
      ext t
      change orderedGap top i t ∈ ({0} : AffineSubspace ℝ ℝ) ↔ _
      simp
    rw [← he]
    exact Measure.addHaar_affineSubspace volume s hs
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null (t := ⋃ i : OrderedGapIndex m, {t | orderedGap top i t = 0})
    · intro t ht
      have hp := (closedOrderedUnitRegion_iff_gaps top t).mp ht.1
      have hn : ¬ ∀ i, 0 < orderedGap top i t := by
        intro h
        exact ht.2 ((orderedUnitRegion_iff_gaps top t).mpr h)
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hp i)⟩
    · exact measure_iUnion_null hnull
  · have hsub : {t | top t ∈ orderedUnitRegion m} ⊆ {t | top t ∈ closedOrderedUnitRegion m} := by
      intro t ht
      exact (closedOrderedUnitRegion_iff_gaps top t).mpr fun i =>
        ((orderedUnitRegion_iff_gaps top t).mp ht i).le
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

end CBetaE

end
