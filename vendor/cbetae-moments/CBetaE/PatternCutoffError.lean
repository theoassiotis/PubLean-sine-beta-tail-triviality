/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CutoffWeightLimit

/-! # Finite-sum errors from interior truncation -/

@[expose] public section

namespace CBetaE.Continuous

noncomputable def patternMass (N k q : ℕ) (delta : ℝ) : ℝ :=
  ∑ a : IPattern N k q, scaledPatternWeight delta a

theorem scaledPatternWeight_nonneg {N k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    (a : IPattern N k q) : 0 ≤ scaledPatternWeight delta a := by
  unfold scaledPatternWeight
  exact mul_nonneg (div_nonneg (a.val.weight_pos hd).le
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (by positivity)

theorem patternBoundaryMass_mono {N k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {eta eta' : ℝ} (he : eta ≤ eta') :
    patternBoundaryMass N k q delta eta ≤ patternBoundaryMass N k q delta eta' := by
  classical
  unfold patternBoundaryMass
  apply Finset.sum_le_sum
  intro a _
  by_cases h : restrict (normalisedSquare a.val) ∈ boundaryLayer k q eta
  · simp only [ite_eq_left h, ite_eq_left (boundaryLayer_mono k q he h), le_refl]
  · simp only [ite_eq_right h]
    split_ifs
    · exact scaledPatternWeight_nonneg hd a
    · exact le_refl _

theorem pattern_cutoff_error {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    {delta : ℝ} (hd : 0 < delta) (eta : ℝ) (f : (FreeIndex k q → ℝ) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hone : Set.EqOn f 1 (interiorCore k q eta)) :
    0 ≤ patternMass N k q delta - patternCutoffSum N k q delta f ∧
    patternMass N k q delta - patternCutoffSum N k q delta f ≤
      patternBoundaryMass N k q delta eta := by
  classical
  have hw := scaledPatternWeight_nonneg (N := N) (k := k) (q := q) hd
  have he : patternMass N k q delta - patternCutoffSum N k q delta f =
      ∑ a : IPattern N k q,
        (scaledPatternWeight delta a - f (restrict (normalisedSquare a.val)) *
          scaledPatternWeight delta a) := by
    rw [Finset.sum_sub_distrib]
    rfl
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro a _
    nlinarith [(hf (restrict (normalisedSquare a.val))).2, hw a]
  · unfold patternBoundaryMass
    apply Finset.sum_le_sum
    intro a _
    let x := restrict (normalisedSquare a.val)
    by_cases hc : x ∈ interiorCore k q eta
    · have hfx : f x = 1 := hone hc
      have hz : scaledPatternWeight delta a - f x * scaledPatternWeight delta a = 0 := by rw [hfx]; ring
      change scaledPatternWeight delta a - f x * scaledPatternWeight delta a ≤ _
      rw [hz]
      split_ifs
      · exact hw a
      · exact le_refl _
    · have hl := region_sdiff_core_subset_layer k q eta
        ⟨normalisedSquare_mem_region hN hq a, hc⟩
      rw [ite_eq_left hl]
      nlinarith [(hf x).1, hw a]

end CBetaE.Continuous

end
