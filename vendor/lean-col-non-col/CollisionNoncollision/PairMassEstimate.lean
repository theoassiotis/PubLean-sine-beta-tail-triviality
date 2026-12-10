module

public import CollisionNoncollision.CapacityBasics
public import CollisionNoncollision.PairStatistic

/-! The pointwise mass bound for the local cutoff and its integration against
the second correlation density, as in (2.6). -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

private theorem enorm_pairCutoff_sq_le {spatialCut h Φ : ℝ → ℝ} {r : ℝ}
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hPhi0 : ∀ t, Φ t ∈ Icc 0 1)
    (hPhiLow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ t = 0) (θ : Configuration) :
    ‖pairCutoff spatialCut h Φ θ‖ₑ ^ (2 : ℕ) ≤ 2 * pairStatistic spatialCut h θ := by
  let S := pairStatistic spatialCut h θ
  change ‖Φ S.toReal‖ₑ ^ (2 : ℕ) ≤ 2 * S
  by_cases hsmall : S.toReal ≤ 1 / 2
  · rw [hPhiLow _ ⟨ENNReal.toReal_nonneg, hsmall⟩]
    simp
  have hS : S ≠ ⊤ := (pairStatistic_lt_top hs θ).ne
  have hbig : (1 : ℝ≥0∞) ≤ 2 * S := by
    have he : ENNReal.ofReal (2 * S.toReal) = (2 : ℝ≥0∞) * S := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hS]
      norm_num
    rw [← he, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hnorm : ‖Φ S.toReal‖ₑ ≤ (1 : ℝ≥0∞) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hPhi0 _).1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hPhi0 _).2
  calc
    ‖Φ S.toReal‖ₑ ^ (2 : ℕ) ≤ (1 : ℝ≥0∞) ^ (2 : ℕ) := pow_le_pow_left' hnorm _
    _ ≤ 2 * S := by simpa using hbig

/-- Equation (2.6) for a nonnegative spatial and gap cutoff, integrated
against the actual second factorial correlation. -/
theorem l2DistanceSq_pairCutoff_le {μ : Law} {ρ : Tuple 2 → ℝ≥0}
    (hρ : IsCorrelation μ 2 ρ) {spatialCut h Φ : ℝ → ℝ} {r : ℝ}
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hSpatial : Measurable spatialCut) (hh : Measurable h)
    (hPhi : Measurable Φ) (hPhi0 : ∀ t, Φ t ∈ Icc 0 1)
    (hPhiLow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ t = 0) :
    l2DistanceSq μ (pairCutoff spatialCut h Φ) 0 ≤
      2 * ∫⁻ q, pairWeight spatialCut h q * (ρ q : ℝ≥0∞) := by
  have hm : Measurable (pairStatistic spatialCut h) := measurable_pairStatistic hSpatial hh
  have hmc : Measurable (pairCutoff spatialCut h Φ) := hPhi.comp hm.ennreal_toReal
  rw [l2DistanceSq_zero_eq_lintegral μ hmc.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ θ, 2 * pairStatistic spatialCut h θ ∂(μ : Measure Configuration) :=
      lintegral_mono (enorm_pairCutoff_sq_le hs hPhi0 hPhiLow)
    _ = 2 * ∫⁻ q, pairWeight spatialCut h q * (ρ q : ℝ≥0∞) := by
      rw [lintegral_const_mul _ hm]
      exact congrArg ((2 : ℝ≥0∞) * ·) (hρ.2.2.2 _ (measurable_pairWeight hSpatial hh))

end

end CollisionNoncollision

end
