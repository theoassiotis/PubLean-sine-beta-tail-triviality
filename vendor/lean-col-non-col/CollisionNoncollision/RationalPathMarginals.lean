module

public import CollisionNoncollision.ContinuousTestDetermining
public import CollisionNoncollision.RationalPathTransitionLimits
public import CollisionNoncollision.TransitionMeasures

                                                                         
                                                           

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem quasiEverywhere_real_marginals_eq_properForm_of_rational {μ : Law} (hcl : Closable μ)
    {P : PathKernel} [IsMarkovKernel P] (hP : HasRationalFormMarginals hcl P) (t : Time) :
    QuasiEverywhere μ (fun θ =>
      (P θ).map (fun ω => ω.val t) = (properFormTransitionKernel hcl t θ).map Sum.inl) := by
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from zero_le) with h0 | ht
  · subst t
    exact hP.mono fun _ hθ => by simpa only [rationalNNReal_zero] using hθ 0
  obtain ⟨F, hF, h01, hDet⟩ := exists_countable_continuous_measureDetermining
  refine (QuasiEverywhere.forall_countable hcl (fun n =>
    quasiEverywhere_transition_eq_properForm_of_continuous hcl hP ht (hF n)
      (isCompact_Icc.isBounded.subset (range_subset_iff.mpr (h01 n))))).mono fun θ hθ => ?_
  let ν := (P θ).map (fun ω => ω.val t)
  let ρ := properFormTransitionKernel hcl t θ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pathEval t).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ρ.map Sum.inl : Measure State) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (ν.comap Sum.inl : Measure Configuration) := ⟨by
    rw [measurableEmbedding_inl_configuration.comap_apply]
    exact measure_lt_top _ _⟩
  apply stateMeasure_eq_of_comap_inl_eq
  rw [measurableEmbedding_inl_configuration.comap_map]
  apply hDet
  intro n
  rw [← integral_onState_eq_integral_comap ν (hF n).measurable]
  have hmeas : Measurable (onState (F n)) := (hF n).measurable.sumElim measurable_const
  change (∫ s, onState (F n) s ∂(P θ).map (fun ω => ω.val t)) = _
  rw [integral_map (measurable_pathEval t).aemeasurable hmeas.aestronglyMeasurable]
  exact hθ n

theorem quasiContinuous_transition_of_rationalFormMarginals {μ : Law} (hcl : Closable μ)
    {P : PathKernel} [IsMarkovKernel P] (hP : HasRationalFormMarginals hcl P)
    {t : Time} (ht : 0 < t) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    QuasiContinuous μ (transition P t f) :=
  (quasiContinuous_integral_properFormTransitionKernel hcl ht hf hfLp).congr_quasiEverywhere hcl
    ((quasiEverywhere_real_marginals_eq_properForm_of_rational hcl hP t).mono fun _ h =>
      (transition_eq_of_marginal_eq hcl h hf).symm)

theorem ae_transition_formSemigroup_of_rationalFormMarginals {μ : Law} (hcl : Closable μ)
    {P : PathKernel} [IsMarkovKernel P] (hP : HasRationalFormMarginals hcl P)
    (t : Time) {f : Configuration → ℝ} (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    transition P t f =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ) := by
  filter_upwards [ae_of_quasiEverywhere (quasiEverywhere_real_marginals_eq_properForm_of_rational hcl hP t),
    ae_integral_properFormTransitionKernel_eq hcl t hf hfLp] with θ hθ h
  exact (transition_eq_of_marginal_eq hcl hθ hf).trans h

end

end CollisionNoncollision

end
