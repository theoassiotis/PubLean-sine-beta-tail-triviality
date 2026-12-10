/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SourceSamplingMass
public import CBetaE.BoundaryBallContainment
public import CBetaE.BoundaryCoefficientMass
public import CBetaE.PatternWeightPositivity

/-! # Actual boundary sample mass is controlled by a slightly larger continuous layer -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem grid_boundary_mass_bound {k q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ eta : ℝ, ∀ S : Finset (GridPoint N k q),
        (∀ z ∈ S, scaledCoordinates N z.val ∈ boundaryLayer k q eta) →
        C * (∑ z ∈ S,
          ((gridIPattern (by omega : 0 < N) hq z).val.weight (2 / beta) /
            (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (2 / beta - 1))) *
              (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q)) ≤
        Real.Gamma (2 / beta) ^ ((k * q) ^ 2) *
          (coefficientMeasure k q beta hb (boundaryLayer k q (eta + B / N))).toReal := by
  classical
  have hd : 0 < 2 / beta := div_pos (by norm_num) hb
  obtain ⟨r, hr, hrsmall, C, hC, hsample⟩ := source_sampling_mass_bound hq hd
  obtain ⟨L, hL, hLip⟩ := uniform_gap_lipschitz_bound k q
  refine ⟨C, hC, 2 * L, by positivity, ?_⟩
  intro N hN eta S hS
  have hNp : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have heps : (0 : ℝ) < 1 / N := by positivity
  have hmain := hsample N hN S
  let balls (z : GridPoint N k q) :=
    Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N)
  let layer := boundaryLayer k q (eta + (2 * L) / N)
  have hsub : (⋃ z ∈ S, balls z) ⊆ layer := by
    intro y hy
    have hstrict := hmain.2 hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hz, hy⟩ := hy
    have ht := compressed_ball_boundary_containment hL.le hLip heps
      (by linarith : r ≤ 1) (hS z hz)
      (by simpa only [balls, div_eq_mul_inv, one_mul] using hy)
      (strictRegion_subset_region k q hstrict)
    simpa only [layer, div_eq_mul_inv, one_mul, mul_assoc] using ht
  have hle := hmain.1.trans (mul_le_mul_right (lintegral_mono_set hsub)
    (ENNReal.ofReal (Real.Gamma (2 / beta) ^ ((k * q) ^ 2))))
  rw [← coefficientMeasure_boundaryLayer k q beta hb] at hle
  have hfinite : coefficientMeasure k q beta hb layer ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    rw [coefficientMeasure_region]
    exact hfin
  have hg : 0 < Real.Gamma (2 / beta) ^ ((k * q) ^ 2) := pow_pos (Real.Gamma_pos_of_pos hd) _
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg.le,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at ht
  have hw (z : GridPoint N k q) : 0 <
      (gridIPattern hNp hq z).val.weight (2 / beta) /
        (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (2 / beta - 1)) :=
    div_pos ((gridIPattern hNp hq z).val.weight_pos hd) (Real.rpow_pos_of_pos hNr _)
  simp_rw [ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg hC.le (hw _).le) (pow_nonneg heps.le _))] at ht
  convert ht using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

end CBetaE.Continuous

end
