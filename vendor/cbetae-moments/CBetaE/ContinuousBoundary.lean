/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousInterior
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Push

/-! # The collision boundary has zero coordinate volume -/

@[expose] public section

open MeasureTheory

namespace CBetaE.Continuous

/-- The reconstruction coordinate as an actual affine map. -/
noncomputable def restoreAffineEntry {k q : ℕ} (p : SquareIndex (k * q)) :
    (FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ :=
  if hp : IsPivot k q p then
    AffineMap.const ℝ _ ((diagonalSize p : ℝ) / 2) -
      (∑ z : ((diagonal p).erase p : Finset (SquareIndex (k * q))),
        (LinearMap.proj (R := ℝ) (φ := fun _ : FreeIndex k q => ℝ)
          ⟨z.val, nonpivot_of_other hp z.property⟩)).toAffineMap
  else (LinearMap.proj (R := ℝ) (φ := fun _ : FreeIndex k q => ℝ) ⟨p, hp⟩).toAffineMap

theorem restoreAffineEntry_apply {k q : ℕ} (p : SquareIndex (k * q))
    (x : FreeIndex k q → ℝ) : restoreAffineEntry p x = restore x p := by
  unfold restoreAffineEntry restore
  split_ifs
  · simp
    apply Finset.sum_congr rfl
    intro z _
    rfl
  · rfl

noncomputable def leftAffineEntry {k q : ℕ} (r : ℕ) (_hr : r ≤ k * q) (i : Fin r) :
    (FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ :=
  restoreAffineEntry (⟨i.val, by omega⟩, ⟨r - 1 - i.val, by omega⟩)

noncomputable def rightAffineEntry {k q : ℕ} (r : ℕ) (_hr : r ≤ k * q) (i : Fin r) :
    (FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ :=
  restoreAffineEntry (⟨k * q - r + i.val, by omega⟩, ⟨k * q - 1 - i.val, by omega⟩)

theorem leftAffineEntry_apply {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) (i : Fin r)
    (x : FreeIndex k q → ℝ) : leftAffineEntry r hr i x = leftRow (restore x) r hr i :=
  restoreAffineEntry_apply _ _

theorem rightAffineEntry_apply {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) (i : Fin r)
    (x : FreeIndex k q → ℝ) : rightAffineEntry r hr i x = rightRow (restore x) r hr i :=
  restoreAffineEntry_apply _ _

abbrev StepIndex (m : ℕ) := (r : Fin m) × Fin r.val
abbrev GapIndex (m : ℕ) := (SquareIndex m × Bool) ⊕ (Bool × StepIndex m × Bool)

/-- All bounding and adjacent interlacing gaps, in a finite index type. -/
noncomputable def gapAffine (k q : ℕ) : GapIndex (k * q) → ((FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ)
  | .inl (p, false) => restoreAffineEntry p
  | .inl (p, true) => AffineMap.const ℝ _ 1 - restoreAffineEntry p
  | .inr (false, ⟨r, i⟩, false) =>
      leftAffineEntry (r.val + 1) r.isLt i.castSucc - leftAffineEntry r.val (by omega) i
  | .inr (false, ⟨r, i⟩, true) =>
      leftAffineEntry r.val (by omega) i - leftAffineEntry (r.val + 1) r.isLt i.succ
  | .inr (true, ⟨r, i⟩, false) =>
      rightAffineEntry (r.val + 1) r.isLt i.castSucc - rightAffineEntry r.val (by omega) i
  | .inr (true, ⟨r, i⟩, true) =>
      rightAffineEntry r.val (by omega) i - rightAffineEntry (r.val + 1) r.isLt i.succ

theorem mem_region_iff_gaps {k q : ℕ} (x : FreeIndex k q → ℝ) :
    x ∈ region k q ↔ ∀ i, 0 ≤ gapAffine k q i x := by
  constructor
  · intro hx i
    rcases i with ⟨p, b⟩ | ⟨b, ⟨r, i⟩, c⟩
    · cases b <;> simp only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        restoreAffineEntry_apply]
      · exact (hx.1 p).1
      · exact sub_nonneg.mpr (hx.1 p).2
    · cases b <;> cases c <;>
        simp only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, rightAffineEntry_apply]
      · exact sub_nonneg.mpr (hx.2.1 r.val r.isLt i).2
      · exact sub_nonneg.mpr (hx.2.1 r.val r.isLt i).1
      · exact sub_nonneg.mpr (hx.2.2 r.val r.isLt i).2
      · exact sub_nonneg.mpr (hx.2.2 r.val r.isLt i).1
  · intro hx
    refine ⟨fun p => ⟨?_, ?_⟩, fun r hr i => ⟨?_, ?_⟩, fun r hr i => ⟨?_, ?_⟩⟩
    · simpa only [gapAffine, restoreAffineEntry_apply] using hx (.inl (p, false))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        restoreAffineEntry_apply, sub_nonneg] using hx (.inl (p, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, sub_nonneg] using
        hx (.inr (false, ⟨⟨r, hr⟩, i⟩, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, sub_nonneg] using
        hx (.inr (false, ⟨⟨r, hr⟩, i⟩, false))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, rightAffineEntry_apply, sub_nonneg] using
        hx (.inr (true, ⟨⟨r, hr⟩, i⟩, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, rightAffineEntry_apply, sub_nonneg] using
        hx (.inr (true, ⟨⟨r, hr⟩, i⟩, false))

theorem mem_strictRegion_iff_gaps {k q : ℕ} (x : FreeIndex k q → ℝ) :
    x ∈ strictRegion k q ↔ ∀ i, 0 < gapAffine k q i x := by
  constructor
  · intro hx i
    rcases i with ⟨p, b⟩ | ⟨b, ⟨r, i⟩, c⟩
    · cases b <;> simp only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        restoreAffineEntry_apply]
      · exact (hx.1 p).1
      · exact sub_pos.mpr (hx.1 p).2
    · cases b <;> cases c <;>
        simp only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, rightAffineEntry_apply]
      · exact sub_pos.mpr (hx.2.1 r.val r.isLt i).2
      · exact sub_pos.mpr (hx.2.1 r.val r.isLt i).1
      · exact sub_pos.mpr (hx.2.2 r.val r.isLt i).2
      · exact sub_pos.mpr (hx.2.2 r.val r.isLt i).1
  · intro hx
    refine ⟨fun p => ⟨?_, ?_⟩, fun r hr i => ⟨?_, ?_⟩, fun r hr i => ⟨?_, ?_⟩⟩
    · simpa only [gapAffine, restoreAffineEntry_apply] using hx (.inl (p, false))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        restoreAffineEntry_apply, sub_pos] using hx (.inl (p, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, sub_pos] using
        hx (.inr (false, ⟨⟨r, hr⟩, i⟩, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, leftAffineEntry_apply, sub_pos] using
        hx (.inr (false, ⟨⟨r, hr⟩, i⟩, false))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, rightAffineEntry_apply, sub_pos] using
        hx (.inr (true, ⟨⟨r, hr⟩, i⟩, true))
    · simpa only [gapAffine, AffineMap.coe_sub, Pi.sub_apply, rightAffineEntry_apply, sub_pos] using
        hx (.inr (true, ⟨⟨r, hr⟩, i⟩, false))

theorem strictRegion_subset_region (k q : ℕ) : strictRegion k q ⊆ region k q := by
  intro x hx
  exact (mem_region_iff_gaps x).mpr fun i => ((mem_strictRegion_iff_gaps x).mp hx i).le

theorem continuous_gapAffine (k q : ℕ) (i : GapIndex (k * q)) :
    Continuous (gapAffine k q i) := by
  rcases i with ⟨p, b⟩ | ⟨b, ⟨r, i⟩, c⟩
  · cases b
    · simpa only [gapAffine, show (restoreAffineEntry p : _ → ℝ) = (fun x => restore x p)
        from funext (restoreAffineEntry_apply p)] using continuous_restore_entry p
    · change Continuous (fun x => 1 - restoreAffineEntry p x)
      simp only [restoreAffineEntry_apply]
      exact continuous_const.sub (continuous_restore_entry p)
  · cases b <;> cases c <;>
      simp only [gapAffine, AffineMap.coe_sub,
        show ∀ r hr i, (leftAffineEntry (k := k) (q := q) r hr i : _ → ℝ) =
          (fun x => leftRow (restore x) r hr i) from fun r hr i => funext (leftAffineEntry_apply r hr i),
        show ∀ r hr i, (rightAffineEntry (k := k) (q := q) r hr i : _ → ℝ) =
          (fun x => rightRow (restore x) r hr i) from fun r hr i => funext (rightAffineEntry_apply r hr i)]
    · exact (continuous_leftRow_entry _ _ _).sub (continuous_leftRow_entry _ _ _)
    · exact (continuous_leftRow_entry _ _ _).sub (continuous_leftRow_entry _ _ _)
    · exact (continuous_rightRow_entry _ _ _).sub (continuous_rightRow_entry _ _ _)
    · exact (continuous_rightRow_entry _ _ _).sub (continuous_rightRow_entry _ _ _)

theorem isOpen_strictRegion (k q : ℕ) : IsOpen (strictRegion k q) := by
  have he : strictRegion k q = ⋂ i, {x | 0 < gapAffine k q i x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_strictRegion_iff_gaps]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_gapAffine k q i)

theorem interior_region_nonempty (k q : ℕ) : (interior (region k q)).Nonempty :=
  ⟨centre k q, (isOpen_strictRegion k q).subset_interior_iff.mpr
    (strictRegion_subset_region k q) (centre_mem_strictRegion k q)⟩

theorem volume_region_pos (k q : ℕ) : 0 < volume (region k q) :=
  Measure.measure_pos_of_nonempty_interior volume (interior_region_nonempty k q)

theorem volume_region_lt_top (k q : ℕ) : volume (region k q) < ⊤ :=
  (isCompact_region k q).measure_lt_top

theorem volume_gap_zero (k q : ℕ) (i : GapIndex (k * q)) :
    volume {x | gapAffine k q i x = 0} = 0 := by
  let s : AffineSubspace ℝ (FreeIndex k q → ℝ) :=
    ({0} : AffineSubspace ℝ ℝ).comap (gapAffine k q i)
  have hs : s ≠ ⊤ := by
    intro he
    have hm : centre k q ∈ s := by rw [he]; trivial
    have hz : gapAffine k q i (centre k q) = 0 := by simpa [s] using hm
    have hp := (mem_strictRegion_iff_gaps _).mp (centre_mem_strictRegion k q) i
    linarith
  have he : (s : Set (FreeIndex k q → ℝ)) = {x | gapAffine k q i x = 0} := by
    ext x
    change gapAffine k q i x ∈ ({0} : AffineSubspace ℝ ℝ) ↔ _
    simp
  rw [← he]
  exact Measure.addHaar_affineSubspace volume s hs

/-- Collision and outer boundary values never affect the coefficient integral. -/
theorem volume_region_sdiff_strictRegion (k q : ℕ) :
    volume (region k q \ strictRegion k q) = 0 := by
  apply measure_mono_null (t := ⋃ i : GapIndex (k * q), {x | gapAffine k q i x = 0})
  · intro x hx
    have hp := (mem_region_iff_gaps x).mp hx.1
    have hn : ¬ ∀ i, 0 < gapAffine k q i x := by
      intro h
      exact hx.2 ((mem_strictRegion_iff_gaps x).mpr h)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hp i)⟩
  · exact measure_iUnion_null fun i => volume_gap_zero k q i

theorem region_ae_eq_strictRegion (k q : ℕ) : region k q =ᵐ[volume] strictRegion k q := by
  apply ae_eq_set.mpr
  refine ⟨volume_region_sdiff_strictRegion k q, ?_⟩
  rw [Set.sdiff_eq_empty.mpr (strictRegion_subset_region k q), measure_empty]

theorem restrict_region_eq_restrict_strictRegion (k q : ℕ) :
    volume.restrict (region k q) = volume.restrict (strictRegion k q) :=
  Measure.restrict_congr_set (region_ae_eq_strictRegion k q)

end CBetaE.Continuous

end
