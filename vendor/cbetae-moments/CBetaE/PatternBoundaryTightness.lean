/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GridBoundaryTightness

/-! # Boundary tightness on the original constrained patterns -/

@[expose] public section

open Filter

namespace CBetaE.Continuous

noncomputable def scaledPatternWeight {N k q : ℕ} (delta : ℝ) (a : IPattern N k q) : ℝ :=
  a.val.weight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) *
    (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q)

noncomputable def patternBoundaryMass (N k q : ℕ) (delta eta : ℝ) : ℝ := by
  classical
  exact ∑ a : IPattern N k q,
    if restrict (normalisedSquare a.val) ∈ boundaryLayer k q eta then
      scaledPatternWeight delta a else 0

/-- The complete normalised weight of patterns near any collision vanishes
uniformly as the boundary layer shrinks. -/
theorem pattern_boundary_tightness {k q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
      ∀ᶠ N in atTop, patternBoundaryMass N k q (2 / beta) eta < eps := by
  classical
  intro eps heps
  obtain ⟨eta, heta, h⟩ := grid_boundary_tightness hq beta hb hfin eps heps
  refine ⟨eta, heta, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with N hN hN2
  have hNp : 0 < N := by omega
  let : NeZero N := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let S := Finset.univ.filter (fun z : GridPoint N k q =>
    scaledCoordinates N z.val ∈ boundaryLayer k q eta)
  have hs := hN hN2 S (by intro z hz; exact (Finset.mem_filter.mp hz).2)
  have he : (∑ z ∈ S, scaledPatternWeight (2 / beta) (gridIPattern hNp hq z)) =
      patternBoundaryMass N k q (2 / beta) eta := by
    rw [show S = Finset.univ.filter (fun z : GridPoint N k q =>
      scaledCoordinates N z.val ∈ boundaryLayer k q eta) from rfl, Finset.sum_filter]
    simp_rw [← normalisedSquare_gridIPattern hNp hq]
    exact sum_grid_eq_sum_patterns hNp hq (fun a =>
      if restrict (normalisedSquare a.val) ∈ boundaryLayer k q eta then
        scaledPatternWeight (2 / beta) a else 0)
  exact he ▸ hs

end CBetaE.Continuous

end
