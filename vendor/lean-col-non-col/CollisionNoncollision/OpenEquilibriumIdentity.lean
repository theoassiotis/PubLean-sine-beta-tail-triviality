module

public import CollisionNoncollision.OpenHittingReduction

/-! The deterministic-horizon consequences of the open-target discounted
equilibrium identity. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

/-- Exponentially weighted mixed probability of hitting by a finite horizon.
The horizon events here include time zero. -/
def mixedDiscountedHitMass {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
    ((μ : Measure Configuration).bind X.laws) (hitsByTime A t.toNNReal)

/-- The open-target representation assumed of the associated
diffusion. The original 1-capacity is used on the left. -/
def OpenEquilibriumIdentity {μ : Law} (X : ProperlyAssociatedDiffusion μ) : Prop :=
  ∀ O : Set Configuration, IsOpen O → capacity μ O = mixedDiscountedHitMass X O

private theorem lintegral_exp_neg_Ioi_eq (a : ℝ) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t))) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi]

private theorem hitsByTime_mono_time (A : Set Configuration) {s t : Time} (hst : s ≤ t) :
    hitsByTime A s ⊆ hitsByTime A t := by
  rintro ω ⟨u, hu, h⟩
  exact ⟨u, hu.trans hst, h⟩

private theorem Ioi_time_subset_positive (T : Time) : Ioi (T : ℝ) ⊆ Ioi (0 : ℝ) :=
  fun _ ht => T.coe_nonneg.trans_lt ht

theorem mixedHitByTime_le_exp_mul_mixedDiscountedHitMass {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) (T : Time) :
    ((μ : Measure Configuration).bind X.laws) (hitsByTime A T) ≤
      ENNReal.ofReal (Real.exp (T : ℝ)) * mixedDiscountedHitMass X A := by
  let P := (μ : Measure Configuration).bind X.laws
  let p := P (hitsByTime A T)
  let W (t : ℝ) := ENNReal.ofReal (Real.exp (-t))
  have hW : Measurable W := (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hLo : W (T : ℝ) * p ≤ mixedDiscountedHitMass X A := by
    calc
      _ = ∫⁻ s in Ioi (T : ℝ), W s * p := by rw [lintegral_mul_const _ hW, lintegral_exp_neg_Ioi_eq]
      _ ≤ ∫⁻ s in Ioi (T : ℝ), W s * P (hitsByTime A s.toNNReal) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hT : T ≤ s.toNNReal := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_mono (le_of_lt hs)
        exact mul_le_mul' le_rfl (measure_mono (hitsByTime_mono_time A hT))
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Ioi_time_subset_positive T) le_rfl) le_rfl
  have hProd : ENNReal.ofReal (Real.exp (T : ℝ)) * W (T : ℝ) = 1 := by
    change ENNReal.ofReal (Real.exp (T : ℝ)) * ENNReal.ofReal (Real.exp (-(T : ℝ))) = 1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hh := mul_le_mul' (le_rfl : ENNReal.ofReal (Real.exp (T : ℝ)) ≤ _) hLo
  rwa [← mul_assoc, hProd, one_mul] at hh

theorem mixedDiscountedHitMass_le_mixedHitByTime_add_exp {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) (T : Time) :
    mixedDiscountedHitMass X A ≤
      ((μ : Measure Configuration).bind X.laws) (hitsByTime A T) +
        ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  have : IsProbabilityMeasure P := isProbabilityMeasure_bind X.laws.aemeasurable
    (Eventually.of_forall fun _ => inferInstance)
  let p := P (hitsByTime A T)
  let W (t : ℝ) := ENNReal.ofReal (Real.exp (-t))
  have hW : Measurable W := (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hW0 : (∫⁻ s in Ioi (0 : ℝ), W s) = 1 := by
    simpa only [W, neg_zero, Real.exp_zero, ENNReal.ofReal_one] using lintegral_exp_neg_Ioi_eq 0
  let F (s : ℝ) := W s * P (hitsByTime A s.toNNReal)
  let Q : Measure ℝ := volume.restrict (Ioi 0)
  have hTail : Q.restrict (Ioi (T : ℝ)) = volume.restrict (Ioi (T : ℝ)) := by
    change ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ioi (T : ℝ)) = _
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_time_subset_positive T)]
  have hTailCost : (∫⁻ s, F s ∂Q.restrict (Ioi (T : ℝ))) ≤ W (T : ℝ) := by
    rw [hTail]
    calc
      _ ≤ ∫⁻ s in Ioi (T : ℝ), W s := lintegral_mono fun s => by
        have hp : P (hitsByTime A s.toNNReal) ≤ 1 := by
          simpa only [measure_univ] using measure_mono (μ := P) (subset_univ (hitsByTime A s.toNNReal))
        exact (mul_le_mul' le_rfl hp).trans_eq (mul_one _)
      _ = _ := lintegral_exp_neg_Ioi_eq _
  have hIic : (∫⁻ s, F s ∂Q.restrict (Iic (T : ℝ))) ≤ p := by
    calc
      _ ≤ ∫⁻ s, W s * p ∂Q.restrict (Iic (T : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        have hT : s.toNNReal ≤ T := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hs
        exact mul_le_mul' le_rfl (measure_mono (hitsByTime_mono_time A hT))
      _ ≤ ∫⁻ s, W s * p ∂Q := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = p := by rw [lintegral_mul_const _ hW, hW0, one_mul]
  change (∫⁻ s, F s ∂Q) ≤ p + W (T : ℝ)
  rw [← lintegral_add_compl _ measurableSet_Iic, compl_Iic]
  exact add_le_add hIic hTailCost

theorem openHittingBounds_of_equilibriumIdentity {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (hOpen : OpenEquilibriumIdentity X) : OpenHittingBounds X := by
  constructor
  · intro O hO T
    rw [hOpen O hO]
    exact mixedHitByTime_le_exp_mul_mixedDiscountedHitMass X O T
  · intro O hO T
    rw [hOpen O hO]
    exact mixedDiscountedHitMass_le_mixedHitByTime_add_exp X O T

end

end CollisionNoncollision

end
