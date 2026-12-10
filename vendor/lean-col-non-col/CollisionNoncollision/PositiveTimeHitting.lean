module

public import CollisionNoncollision.CollisionInitialNull
public import CollisionNoncollision.PathExceptionalAvoidance

                                                               
                                                                       

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

def hitsPositiveTime (A : Set Configuration) : Set Path :=
  {ω | ∃ t : Time, 0 < t ∧ ω.val t ∈ Sum.inl '' A}

private theorem hits_ae_eq_hitsPositiveTime_of_no_start {ν : Measure Path}
    {A : Set Configuration} (hν : ∀ᵐ ω ∂ν, ω.val 0 ∉ Sum.inl '' A) :
    hits A =ᵐ[ν] hitsPositiveTime A := by
  filter_upwards [hν] with ω hω
  apply propext
  rw [mem_hits_iff]
  constructor
  · rintro ⟨t, θ, hθ, ht⟩
    have hpos : 0 < t := by
      apply pos_iff_ne_zero.mpr
      rintro rfl
      exact hω ⟨θ, hθ, ht.symm⟩
    exact ⟨t, hpos, θ, hθ, ht.symm⟩
  · rintro ⟨t, _, θ, hθ, ht⟩
    exact ⟨t, θ, hθ, ht.symm⟩

theorem mixedHitProbability_eq_positiveTime_of_measure_eq_zero {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) {A : Set Configuration}
    (hA : MeasurableSet A) (hμA : (μ : Measure Configuration) A = 0) :
    mixedHitProbability X A =
      ((μ : Measure Configuration).bind X.laws) (hitsPositiveTime A) := by
  apply measure_congr (hits_ae_eq_hitsPositiveTime_of_no_start ?_)
  let event : Set Path := {ω | ω.val 0 ∈ Sum.inl '' A}
  have hEvent : MeasurableSet event :=
    measurable_pathEval 0 (measurableEmbedding_inl_configuration.measurableSet_image' hA)
  have hSet : {ω : Path | ¬ ω.val 0 ∉ Sum.inl '' A} = event := by
    ext ω
    simp [event]
  have hAE : ∀ᵐ θ ∂(μ : Measure Configuration), X.laws θ event = 0 := by
    have hA0 : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ A := by
      exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hμA)
    filter_upwards [ae_of_quasiEverywhere X.starts, hA0] with θ hθ hnot
    have hθ' : ∀ᵐ ω ∂X.laws θ, ω.val 0 ∉ Sum.inl '' A := by
      filter_upwards [hθ] with ω hω
      rw [hω]
      rintro ⟨γ, hγ, he⟩
      exact hnot ((Sum.inl_injective he) ▸ hγ)
    simpa only [hSet] using (ae_iff.mp hθ')
  apply ae_iff.mpr
  rw [hSet, Measure.bind_apply hEvent X.laws.aemeasurable]
  exact (lintegral_congr_ae hAE).trans lintegral_zero

/-- For a capacity-null target, q.e. initial configurations give the same
strict-time and time-zero-inclusive probabilities. -/
theorem quasiEverywhere_hitProbability_eq_positiveTime_of_capacity_eq_zero {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) {A : Set Configuration}
    (hA : MeasurableSet A) (hcap : capacity μ A = 0) :
    QuasiEverywhere μ (fun θ => hitProbability X A θ = X.laws θ (hitsPositiveTime A)) :=
  (X.quasiEverywhere_ae_pathEval_not_mem_capacity_null hcl 0 hA hcap).mono
    fun _ hθ => measure_congr (hits_ae_eq_hitsPositiveTime_of_no_start hθ)

theorem mixedHitProbability_collision_eq_positiveTime_of_assumption13 {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hμ : Assumption13 μ) :
    mixedHitProbability X collision =
      ((μ : Measure Configuration).bind X.laws) (hitsPositiveTime collision) :=
  mixedHitProbability_eq_positiveTime_of_measure_eq_zero X measurableSet_collision
    (collision_measure_eq_zero_of_assumption13 hμ)

end

end CollisionNoncollision

end
