/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CoefficientMeasure
public import CBetaE.AffineCompressionBalls
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Compact interior cores and shrinking collision layers -/

@[expose] public section

namespace CBetaE.Continuous

noncomputable def boundaryLayer (k q : ℕ) (eta : ℝ) : Set (FreeIndex k q → ℝ) :=
  region k q ∩ ⋃ i : GapIndex (k * q), {x | gapAffine k q i x ≤ eta}

noncomputable def interiorCore (k q : ℕ) (eta : ℝ) : Set (FreeIndex k q → ℝ) :=
  region k q ∩ ⋂ i : GapIndex (k * q), {x | eta ≤ gapAffine k q i x}

theorem isClosed_boundaryLayer (k q : ℕ) (eta : ℝ) : IsClosed (boundaryLayer k q eta) :=
  (isClosed_region k q).inter (isClosed_iUnion_of_finite fun i =>
    isClosed_le (continuous_gapAffine k q i) continuous_const)

theorem isClosed_interiorCore (k q : ℕ) (eta : ℝ) : IsClosed (interiorCore k q eta) :=
  (isClosed_region k q).inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_gapAffine k q i))

theorem isCompact_interiorCore (k q : ℕ) (eta : ℝ) : IsCompact (interiorCore k q eta) :=
  (isCompact_region k q).of_isClosed_subset (isClosed_interiorCore k q eta)
    Set.inter_subset_left

theorem interiorCore_subset_strictRegion (k q : ℕ) {eta : ℝ} (heta : 0 < eta) :
    interiorCore k q eta ⊆ strictRegion k q := by
  intro x hx
  apply (mem_strictRegion_iff_gaps x).mpr
  intro i
  exact heta.trans_le (Set.mem_iInter.mp hx.2 i)

theorem boundaryLayer_mono (k q : ℕ) {eta eta' : ℝ} (h : eta ≤ eta') :
    boundaryLayer k q eta ⊆ boundaryLayer k q eta' := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
  exact Set.mem_iUnion.mpr ⟨i, hi.trans h⟩

theorem region_sdiff_core_subset_layer (k q : ℕ) (eta : ℝ) :
    region k q \ interiorCore k q eta ⊆ boundaryLayer k q eta := by
  intro x hx
  have hn : ¬ ∀ i, eta ≤ gapAffine k q i x := by
    intro h
    exact hx.2 ⟨hx.1, Set.mem_iInter.mpr h⟩
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨hx.1, Set.mem_iUnion.mpr ⟨i, hi.le⟩⟩

/-- A point in every shrinking layer is necessarily on the null collision boundary. -/
theorem iInter_boundaryLayer_subset_boundary (k q : ℕ) :
    (⋂ n : ℕ, boundaryLayer k q (1 / ((n : ℝ) + 1))) ⊆ region k q \ strictRegion k q := by
  intro x hx
  have hregion := (Set.mem_iInter.mp hx 0).1
  refine ⟨hregion, ?_⟩
  intro hs
  obtain ⟨c, hc, _hc', hb⟩ := finite_positive_lower_bound
    (fun i => gapAffine k q i x) ((mem_strictRegion_iff_gaps x).mp hs)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  have hlayer := (Set.mem_iInter.mp hx n).2
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hlayer
  exact (not_lt_of_ge (hb i)) (hi.trans_lt hn)

end CBetaE.Continuous

end
