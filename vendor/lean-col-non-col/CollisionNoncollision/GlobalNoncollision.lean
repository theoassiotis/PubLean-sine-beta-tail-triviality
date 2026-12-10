module

public import CollisionNoncollision.ClosedLattice
public import CollisionNoncollision.CriticalPairEnergy

                                                                        
                                                                         
                                                          

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The zero-capacity conclusion of Theorem 1.2 under Assumption 1.1. -/
theorem collision_capacity_eq_zero {μ : Law} (hμ : Assumption11 μ) : capacity μ collision = 0 := by
  rw [collision_eq_iUnion_localizedCollision]
  apply capacity_iUnion_eq_zero_of_nonnegative_core_tests hμ.1
  intro n δ hδ
  let m : ℝ := (n : ℝ) + 1
  let r := m + 1
  have hr : 0 < r := by positivity
  have hmr : m < r := by dsimp [r]; linarith
  have hE := criticalPairCutoff_preEnergy_tendsto_zero hμ hr hmr
  have hL := criticalPairCutoff_l2_tendsto_zero hμ hr hmr
  have hlim : Tendsto (fun ε => 4 * (preEnergy μ (criticalPairCutoff m r ε) +
      l2DistanceSq μ (criticalPairCutoff m r ε) 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ENNReal.Tendsto.const_mul (a := 4) (hE.add hL) (Or.inr (by norm_num))
  have hae : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧
      preEnergy μ (criticalPairCutoff m r ε) < ⊤ ∧
      4 * (preEnergy μ (criticalPairCutoff m r ε) +
        l2DistanceSq μ (criticalPairCutoff m r ε) 0) ≤ ENNReal.ofReal δ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      hE.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < ⊤ from bot_lt_top)),
      ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.ofReal_pos.mpr hδ)] with ε hε hε1 hfin hcost
    exact ⟨hε, hε1, hfin, hcost⟩
  obtain ⟨ε, hε, hε1, hfin, hcost⟩ := hae.exists
  let f := criticalPairCutoff m r ε
  let O := {θ | 1 / 2 < f θ}
  have hf : IsCore μ f := isCore_criticalPairCutoff hr hmr hε hε1 hfin
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_criticalPairCutoff hmr hε hε1)
  refine ⟨O, ⟨fun θ => 2 * f θ, hf.const_mul 2⟩, hO, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    change 1 / 2 < criticalPairCutoff m r ε θ
    rw [criticalPairCutoff_eq_one hmr hθ]
    norm_num
  · intro θ
    exact mul_nonneg (by norm_num) (criticalPairCutoff_mem_Icc m r ε θ).1
  · filter_upwards [ae_restrict_mem hO.measurableSet] with θ hθ
    change 1 / 2 < f θ at hθ
    linarith
  · change preEnergy μ (fun θ => 2 * f θ) + l2DistanceSq μ (fun θ => 2 * f θ) 0 ≤ _
    rw [preEnergy_const_mul, l2DistanceSq_const_mul_zero μ 2 hf.2.1.aestronglyMeasurable, ← mul_add]
    norm_num
    exact hcost

end

end CollisionNoncollision

end
