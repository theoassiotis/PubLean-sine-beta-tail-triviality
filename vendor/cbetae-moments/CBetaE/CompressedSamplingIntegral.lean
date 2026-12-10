/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffinePowerLocalIntegral
public import CBetaE.CompressedGridBalls

/-! # Summing the compressed-ball comparison without overcounting mass -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

/-- Every finite set of regularised grid samples is controlled by continuous
density mass in disjoint compressed balls. This is the quantitative estimate
needed to control selected boundary samples, rather than merely counting them. -/
theorem compressed_sampling_integral_bound {k q : ℕ} {κ : Type*} [Fintype κ]
    (f : κ → ((FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ)) (p : κ → ℝ)
    (hc : ∀ i, 0 < f i (centre k q)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ S : Finset (GridPoint N k q),
        (∀ z ∈ S, ∀ i, 0 ≤ f i (scaledCoordinates N z.val)) →
        (∑ z ∈ S, ENNReal.ofReal
          (C * regularisedAffinePowerProduct f p (1 / N) (scaledCoordinates N z.val) *
            (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q))) ≤
        ∫⁻ x in ⋃ z ∈ S,
          Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N),
          ENNReal.ofReal (affinePowerProduct f p x) := by
  classical
  obtain ⟨r, hr, hrsmall, C, hC, hlocal⟩ := affine_power_local_integral f p (centre k q) hc
  refine ⟨r, hr, hrsmall, C, hC, ?_⟩
  intro N hN S hS
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have heps : (0 : ℝ) < 1 / N := by positivity
  have heps' : (1 : ℝ) / N ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hN
  let balls (z : GridPoint N k q) :=
    Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N)
  have hdisjoint : Set.PairwiseDisjoint (S : Set (GridPoint N k q)) balls := by
    intro z _ w _ hzw
    exact compressed_grid_balls_disjoint hN hrsmall hzw
  have hm (z : GridPoint N k q) : MeasurableSet (balls z) := measurableSet_closedBall
  calc
    _ ≤ ∑ z ∈ S, ∫⁻ x in balls z, ENNReal.ofReal (affinePowerProduct f p x) := by
      apply Finset.sum_le_sum
      intro z hz
      have h := hlocal (1 / N) heps heps' (scaledCoordinates N z.val) (hS z hz)
      simpa only [balls, compress, div_eq_mul_inv, one_mul] using h.1
    _ = _ := (lintegral_biUnion_finset hdisjoint (fun z _ => hm z)
      (fun x => ENNReal.ofReal (affinePowerProduct f p x))).symm

end CBetaE.Continuous

end
