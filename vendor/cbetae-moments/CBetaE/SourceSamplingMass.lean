/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SourceDensityMass
public import CBetaE.AffinePowerLocalIntegral
public import CBetaE.CompressedGridBalls

/-! # Quantitative continuous-mass control of the actual discrete source samples -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem normalisedSquare_gridIPattern {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (z : GridPoint N k q) :
    restrict (normalisedSquare (gridIPattern hN hq z).val) = scaledCoordinates N z.val := by
  have h := scaledCoordinates_patternGrid hN hq (gridIPattern hN hq z)
  rw [patternGrid_gridIPattern] at h
  exact h.symm

/-- Every finite set of actual normalized source weights is bounded by coefficient
mass in disjoint interior balls, with constants uniform in N and in the sample set.
The balls are certified to remain in the strict source region. -/
theorem source_sampling_mass_bound {k q : ℕ} (hq : 0 < q) {delta : ℝ} (hd : 0 < delta) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ S : Finset (GridPoint N k q),
        (∑ z ∈ S, ENNReal.ofReal
          (C * ((gridIPattern (by omega : 0 < N) hq z).val.weight delta /
            (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1))) *
              (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q))) ≤
          ENNReal.ofReal (Real.Gamma delta ^ ((k * q) ^ 2)) *
            (∫⁻ x in ⋃ z ∈ S,
              Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N),
              arrayDensity k q delta hd x) ∧
        (⋃ z ∈ S, Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N)) ⊆
          strictRegion k q := by
  classical
  obtain ⟨_L, _hL, U, hU, hweight⟩ := pairedWeight_regularised_bounds hd (k * q)
  obtain ⟨r, hr, hrsmall, C₀, hC₀, hlocal⟩ := affine_power_local_integral
    (sourceGap k q) (sourcePower k q delta) (centre k q) (sourceGap_centre_pos k q)
  refine ⟨r, hr, hrsmall, C₀ / U, div_pos hC₀ hU, ?_⟩
  intro N hN S
  have hNp : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  have heps : (0 : ℝ) < 1 / N := by positivity
  have heps' : (1 : ℝ) / N ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hN
  let balls (z : GridPoint N k q) :=
    Metric.closedBall (compress k q (1 / N) (scaledCoordinates N z.val)) (r / N)
  have hinside (z : GridPoint N k q) : balls z ⊆ strictRegion k q := by
    intro y hy
    apply strictRegion_of_sourceGap_pos
    have h := (hlocal (1 / N) heps heps' (scaledCoordinates N z.val)
      (sourceGap_nonneg z.property)).2
    apply h y
    simpa only [balls, compress, div_eq_mul_inv, one_mul] using hy
  have hsub : (⋃ z ∈ S, balls z) ⊆ strictRegion k q := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, _hz, hy⟩ := hy
    exact hinside z hy
  have hm : MeasurableSet (⋃ z ∈ S, balls z) := by
    exact S.measurableSet_biUnion (fun _ _ => measurableSet_closedBall)
  have hdisjoint : Set.PairwiseDisjoint (S : Set (GridPoint N k q)) balls := by
    intro z _ w _ hzw
    exact compressed_grid_balls_disjoint hN hrsmall hzw
  refine ⟨?_, hsub⟩
  calc
    _ ≤ ∑ z ∈ S, ∫⁻ x in balls z,
        ENNReal.ofReal (affinePowerProduct (sourceGap k q) (sourcePower k q delta) x) := by
      apply Finset.sum_le_sum
      intro z _hz
      let a := gridIPattern hNp hq z
      have hnorm : 0 < (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) :=
        Real.rpow_pos_of_pos hNr _
      have hw := div_le_div_of_nonneg_right (hweight N a.val).2 hnorm.le
      rw [mul_div_assoc] at hw
      rw [← sourceAtom_regularised_eq_weight hNp hq delta a,
        normalisedSquare_gridIPattern hNp hq z] at hw
      have hscaled := mul_le_mul_of_nonneg_left hw (div_pos hC₀ hU).le
      have he : (C₀ / U) * (U * regularisedAffinePowerProduct (sourceGap k q)
          (sourcePower k q delta) (1 / N) (scaledCoordinates N z.val)) =
        C₀ * regularisedAffinePowerProduct (sourceGap k q)
          (sourcePower k q delta) (1 / N) (scaledCoordinates N z.val) := by field_simp
      rw [he] at hscaled
      apply le_trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hscaled (pow_nonneg heps.le _)))
      have ht := (hlocal (1 / N) heps heps' (scaledCoordinates N z.val)
        (sourceGap_nonneg z.property)).1
      simpa only [balls, compress, div_eq_mul_inv, one_mul] using ht
    _ = ∫⁻ x in ⋃ z ∈ S, balls z,
        ENNReal.ofReal (affinePowerProduct (sourceGap k q) (sourcePower k q delta) x) :=
      (lintegral_biUnion_finset hdisjoint (fun _ _ => measurableSet_closedBall) _).symm
    _ = _ := sourceAtom_integral_eq_density hd hm hsub

end CBetaE.Continuous

end
