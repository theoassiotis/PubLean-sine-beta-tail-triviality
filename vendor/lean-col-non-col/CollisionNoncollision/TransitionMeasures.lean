module

public import CollisionNoncollision.TransitionTimeContinuity
public import Mathlib.MeasureTheory.Measure.Comap

                                                                                         

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set

noncomputable section

theorem measurableEmbedding_inl_configuration : MeasurableEmbedding (Sum.inl : Configuration → State) := by
  refine ⟨Sum.inl_injective, measurable_inl, fun A hA => ?_⟩
  apply measurableSet_sum_iff.mpr
  exact ⟨by rwa [preimage_image_eq _ Sum.inl_injective], by simp⟩

/-- The state distribution at a deterministic time, including possible cemetery mass. -/
def transitionStateMeasure {μ : Law} (X : ProperlyAssociatedDiffusion μ) (t : Time) (θ : Configuration) :
    Measure State :=
  (X.laws θ).map (fun ω : Path => ω.val t)

instance {μ : Law} (X : ProperlyAssociatedDiffusion μ) (t : Time) (θ : Configuration) :
    IsProbabilityMeasure (transitionStateMeasure X t θ) := by
  let : IsMarkovKernel X.laws := X.markov
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pathEval t).aemeasurable).mpr inferInstance

/-- The restriction of the marginal to living configurations. -/
def transitionConfigurationMeasure {μ : Law} (X : ProperlyAssociatedDiffusion μ) (t : Time)
    (θ : Configuration) : Measure Configuration :=
  (transitionStateMeasure X t θ).comap Sum.inl

instance {μ : Law} (X : ProperlyAssociatedDiffusion μ) (t : Time) (θ : Configuration) :
    IsFiniteMeasure (transitionConfigurationMeasure X t θ) := by
  constructor
  rw [transitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply]
  exact measure_lt_top _ _

theorem integral_onState_eq_integral_comap (ν : Measure State)
    {f : Configuration → ℝ} (hf : Measurable f) :
    ∫ s, onState f s ∂ν = ∫ γ, f γ ∂ν.comap Sum.inl := by
  have hm : Measurable (onState f) := hf.sumElim measurable_const
  let ι : Configuration → State := Sum.inl
  have hι : MeasurableEmbedding ι := measurableEmbedding_inl_configuration
  symm
  calc
    _ = ∫ s, onState f s ∂((ν.comap ι).map ι) :=
      (integral_map hι.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ s in range ι, onState f s ∂ν := by rw [hι.map_comap]
    _ = ∫ s, onState f s ∂ν := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      cases s with
      | inl γ => exact (hs (mem_range_self γ)).elim
      | inr _ => rfl

theorem integral_transitionConfigurationMeasure {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (t : Time) (θ : Configuration) {f : Configuration → ℝ} (hf : Measurable f) :
    ∫ γ, f γ ∂transitionConfigurationMeasure X t θ = transition X.laws t f θ := by
  rw [transitionConfigurationMeasure, ← integral_onState_eq_integral_comap _ hf]
  exact integral_map (measurable_pathEval t).aemeasurable (hf.sumElim measurable_const).aestronglyMeasurable

theorem stateMeasure_eq_of_comap_inl_eq {ν ν' : Measure State}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ν.comap Sum.inl = ν'.comap Sum.inl) : ν = ν' := by
  let ι : Configuration → State := Sum.inl
  have hι : MeasurableEmbedding ι := measurableEmbedding_inl_configuration
  have hrange : ν.restrict (range ι) = ν'.restrict (range ι) := by
    rw [← hι.map_comap, ← hι.map_comap]
    exact congrArg (Measure.map ι) h
  have hSub (A : Set State) (hA : MeasurableSet A) (hc : cemetery ∉ A) : ν A = ν' A := by
    have he : A ∩ range ι = A := inter_eq_left.mpr fun s hs => by
      cases s with
      | inl γ => exact mem_range_self γ
      | inr u => cases u; exact (hc hs).elim
    have hr := congrArg (fun m : Measure State => m A) hrange
    simpa only [Measure.restrict_apply hA, he] using hr
  ext A hA
  by_cases hca : cemetery ∈ A
  · have he := hSub Aᶜ hA.compl (by simpa)
    rw [← compl_compl A, measure_compl hA.compl (by finiteness),
      measure_compl hA.compl (by finiteness), he, measure_univ, measure_univ]
  · exact hSub A hA hca


theorem transitionStateMeasure_eq_of_configurationMeasure_eq {μ : Law}
    {X Y : ProperlyAssociatedDiffusion μ} {t : Time} {θ : Configuration}
    (h : transitionConfigurationMeasure X t θ = transitionConfigurationMeasure Y t θ) :
    transitionStateMeasure X t θ = transitionStateMeasure Y t θ :=
  stateMeasure_eq_of_comap_inl_eq h

end

end CollisionNoncollision

end
