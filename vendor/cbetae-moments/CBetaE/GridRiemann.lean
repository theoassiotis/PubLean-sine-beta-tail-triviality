/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.LatticeEquivalence
public import CBetaE.CoefficientMeasure
public import Mathlib.Analysis.BoxIntegral.UnitPartition

/-! # Lattice-count convergence on the exact continuous region -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology Pointwise

namespace CBetaE.Continuous

/-- The real lattice carrier used by Mathlib's Riemann-sum theorem. -/
noncomputable def realGrid (N k q : ℕ) : Set (FreeIndex k q → ℝ) :=
  region k q ∩ (N : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (FreeIndex k q))) : Set (FreeIndex k q → ℝ))

noncomputable def gridRealEquiv {N k q : ℕ} [NeZero N] :
    GridPoint N k q ≃ realGrid N k q :=
  Equiv.ofBijective (fun z => ⟨scaledCoordinates N z.val, z.property,
    BoxIntegral.unitPartition.mem_smul_span_iff.mpr (fun i => ⟨z.val i, by
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      change (z.val i : ℝ) = (N : ℝ) * ((z.val i : ℝ) / N)
      field_simp⟩)⟩) (by
    constructor
    · intro z w hzw
      apply Subtype.ext
      funext i
      have he := congrFun (congrArg Subtype.val hzw) i
      change (z.val i : ℝ) / N = (w.val i : ℝ) / N at he
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      have h := (div_left_inj' hN).mp he
      exact_mod_cast h
    · intro x
      have hx := BoxIntegral.unitPartition.mem_smul_span_iff.mp x.property.2
      choose z hz using hx
      have he : scaledCoordinates N z = x.val := by
        funext i
        have h := hz i
        change (z i : ℝ) = (N : ℝ) * x.val i at h
        unfold scaledCoordinates
        rw [h]
        have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        field_simp
      exact ⟨⟨z, he ▸ x.property.1⟩, Subtype.ext he⟩)

theorem card_patterns_eq_card_realGrid {N k q : ℕ} [NeZero N] (hq : 0 < q) :
    Nat.card (IPattern N k q) = Nat.card (realGrid N k q) :=
  Nat.card_congr ((patternGridEquiv (Nat.pos_of_neZero N) hq).trans gridRealEquiv)

theorem sum_patterns_eq_realGrid_tsum {N k q : ℕ} [NeZero N] (hq : 0 < q)
    (F : (FreeIndex k q → ℝ) → ℝ) :
    (∑ a : IPattern N k q, F (restrict (normalisedSquare a.val))) =
      ∑' x : realGrid N k q, F x.val := by
  let e : IPattern N k q ≃ realGrid N k q :=
    (patternGridEquiv (Nat.pos_of_neZero N) hq).trans gridRealEquiv
  have hs := e.tsum_eq (fun x => F x.val)
  rw [tsum_fintype] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg F
  exact (scaledCoordinates_patternGrid (Nat.pos_of_neZero N) hq a).symm

/-- Continuous test functions have genuine Riemann sums on the exact pattern grid.
This does not assert convergence for the potentially singular coefficient density. -/
theorem tendsto_pattern_riemann_sum (k q : ℕ) (hq : 0 < q)
    (F : (FreeIndex k q → ℝ) → ℝ) (hF : Continuous F) :
    Tendsto (fun N : ℕ =>
      (∑ a : IPattern N k q, F (restrict (normalisedSquare a.val))) /
        (N : ℝ) ^ ((k * q) ^ 2 - (k - 1))) atTop
      (𝓝 (∫ x in region k q, F x)) := by
  have h := tendsto_tsum_div_pow_atTop_integral (region k q) F hF
    (isCompact_region k q).isBounded (isClosed_region k q).measurableSet
    (volume_frontier_region k q)
  change Tendsto (fun N : ℕ => (∑' x : realGrid N k q, F x.val) /
    (N : ℝ) ^ Fintype.card (FreeIndex k q)) atTop _ at h
  rw [card_freeIndex hq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  rw [sum_patterns_eq_realGrid_tsum hq]

/-- The exact constrained discrete array count has the expected volume asymptotic. -/
theorem tendsto_pattern_count (k q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => (Nat.card (IPattern N k q) : ℝ) /
      (N : ℝ) ^ ((k * q) ^ 2 - (k - 1))) atTop (𝓝 (volume (region k q)).toReal) := by
  have h := tendsto_card_div_pow_atTop_volume (region k q)
    (isCompact_region k q).isBounded (isClosed_region k q).measurableSet
    (volume_frontier_region k q)
  change Tendsto (fun N : ℕ => (Nat.card (realGrid N k q) : ℝ) /
    (N : ℝ) ^ Fintype.card (FreeIndex k q)) atTop _ at h
  rw [card_freeIndex hq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  rw [card_patterns_eq_card_realGrid hq]

end CBetaE.Continuous

end
