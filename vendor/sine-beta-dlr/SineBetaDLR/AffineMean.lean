module

public import SineBetaDLR.CircularTilt
public import SineBetaDLR.ReplacementLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

theorem dilationStatistic_bounded_fibre {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∃ C : ℝ, ∀ η ∈ Configuration.fibre (box L) N, |dilationStatistic L η| ≤ C := by
  have hImage := (isCompact_box L).image (continuous_intervalPotential hL)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hImage.isBounded
  refine ⟨(N : ℝ) * B + |backgroundEnergy L|, fun η hη => ?_⟩
  have hAbs : |∫ x, intervalPotential L x ∂η.measure| ≤ (N : ℝ) * B := by
    obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre (intervalWindow L hL).measurable hη
    rw [← hx, Configuration.integral_ofTuple]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
        hB (intervalPotential L (x i)) (mem_image_of_mem _ (x i).property))
  exact (abs_sub _ _).trans (add_le_add hAbs le_rfl)

theorem measurable_dilationStatistic {L : ℝ} (hL : 0 < L) :
    Measurable (dilationStatistic L) :=
  (measurable_counting_integral (continuous_intervalPotential hL).measurable).sub_const _

theorem integrable_dilationStatistic_of_ae_fibre {μ : Measure Configuration} [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 < L) (N : ℕ)
    (hF : ∀ᵐ η ∂μ, η ∈ Configuration.fibre (box L) N) :
    Integrable (dilationStatistic L) μ := by
  obtain ⟨C, hC⟩ := dilationStatistic_bounded_fibre hL N
  apply (integrable_const (μ := μ) C).mono' (measurable_dilationStatistic hL).aestronglyMeasurable
  filter_upwards [hF] with η hFibre
  rw [Real.norm_eq_abs]
  exact hC η hFibre

/-- The circular reference mean of the affine statistic is zero because
the expected counting measure on the window equals its Lebesgue background. -/
theorem integral_dilationStatistic_periodicGibbs_zero {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    (∫ η, dilationStatistic (N : ℝ) η ∂periodicGibbsConfigurationLaw β N) = 0 := by
  let L : ℝ := N
  have hL : 0 < L := Nat.cast_pos.mpr hN
  let Q := periodicGibbsConfigurationLaw β N
  let _ : IsProbabilityMeasure Q := periodicGibbsConfigurationLaw_probability hβ N
  let κ := restrictedCountKernel (box L) (intervalWindow L hL).measurable
  let _ : IsSFiniteKernel κ :=
    restrictedCountKernel_sFinite (intervalWindow L hL).measurable (intervalWindow L hL).bounded
  let ν := Kernel.const Unit Q
  have hMean : (κ ∘ₖ ν) () = volume.restrict (box L) := by
    ext B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.const_apply, Measure.restrict_apply hB]
    change (∫⁻ η, (η.measure.restrict (box L)) B ∂Q) = _
    simp_rw [Measure.restrict_apply hB]
    have hBS : MeasurableSet (B ∩ box (N : ℝ)) := hB.inter (measurableSet_box _)
    have hI := periodicGibbsConfigurationLaw_intensity hβ N hN hBS
    rw [inter_assoc, inter_self] at hI
    exact hI
  have hU : Integrable (intervalPotential L) ((κ ∘ₖ ν) ()) := by
    rw [hMean]
    exact (continuous_intervalPotential hL).continuousOn.integrableOn_compact (isCompact_box L)
  have hF := (ae_periodicGibbs_periodicComparison_good hβ N hN).mono (fun η hη => hη.1)
  have heq := Kernel.integral_comp (κ := ν) (η := κ) (a := ()) hU
  change (∫ x, intervalPotential L x ∂((κ ∘ₖ ν) ())) =
      ∫ η, (∫ x in box L, intervalPotential L x ∂η.measure) ∂Q at heq
  rw [hMean] at heq
  let B := backgroundEnergy L
  have hInner : Integrable (fun η : Configuration =>
      ∫ x in box L, intervalPotential L x ∂η.measure) Q :=
    hU.integral_comp
  change (∫ η, dilationStatistic L η ∂Q) = 0
  calc
    _ = ∫ η, ((∫ x in box L, intervalPotential L x ∂η.measure) - B) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hF] with η hη
      have hRes : η.measure.restrict (box L) = η.measure :=
        Measure.restrict_eq_self_of_ae_mem hη.1
      rw [dilationStatistic, hRes]
    _ = _ := by
      rw [integral_sub hInner (integrable_const B), ← heq]
      simp [B, backgroundEnergy]

end

end SineBetaDLR

end
