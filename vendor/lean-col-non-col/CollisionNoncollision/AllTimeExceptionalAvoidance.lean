module

public import CollisionNoncollision.OpenPenaltyMassRepresentation
public import CollisionNoncollision.PathRestart

/-! Borel path envelopes and all-time avoidance of original capacity-null sets. -/

@[expose] public section
namespace CollisionNoncollision
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
noncomputable section

theorem exists_measurable_capacity_null_superset {μ : Law} (hcl : Closable μ)
    {A : Set Configuration} (hA : capacity μ A = 0) :
    ∃ B : Set Configuration, A ⊆ B ∧ MeasurableSet B ∧ capacity μ B = 0 := by
  obtain ⟨F, hF, hSub⟩ := formExceptional_of_capacity_eq_zero hcl hA
  exact ⟨(⋃ n, F n)ᶜ, hSub, (MeasurableSet.iUnion fun n => (hF.2.1 n).measurableSet).compl,
    hF.capacity_compl_iUnion_eq_zero⟩

theorem quasiEverywhere_pathShift_preimage_null_of_mixed_null {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {E : Set Path} (hE : MeasurableSet E)
    (hMix : ((μ : Measure Configuration).bind X.laws) E = 0) (t : Time) (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => X.laws θ (pathShift t ⁻¹' E) = 0) := by
  let : IsMarkovKernel X.laws := X.markov
  let N := {γ : Configuration | X.laws γ E ≠ 0}
  have hN : MeasurableSet N := (measurableSet_eq_fun (X.laws.measurable_coe hE) measurable_const).compl
  have hN0 : (μ : Measure Configuration) N = 0 := by
    have hi : (∫⁻ γ, X.laws γ E ∂(μ : Measure Configuration)) = 0 := by
      rwa [Measure.bind_apply hE X.laws.aemeasurable] at hMix
    exact ae_iff.mp ((lintegral_eq_zero_iff (X.laws.measurable_coe hE)).mp hi)
  refine (QuasiEverywhere.and hcl (quasiEverywhere_pathShift_law_eq_restart hcl X t ht)
    (X.quasiEverywhere_pathEval_null hcl t ht hN hN0)).mono ?_
  intro θ ⟨hRestart, hNull⟩
  have hνN : transitionConfigurationMeasure X t θ N = 0 := by
    rw [transitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply,
      transitionStateMeasure, Measure.map_apply (measurable_pathEval t)
        (measurableEmbedding_inl_configuration.measurableSet_image' hN)]
    exact hNull
  have hν : ∀ᵐ γ ∂transitionConfigurationMeasure X t θ, X.laws γ E = 0 :=
    ae_iff.mpr hνN
  have he := congrArg (fun ν : Measure Path => ν E) hRestart
  rw [Measure.map_apply (measurable_pathShift t) hE,
    Measure.bind_apply hE X.laws.aemeasurable] at he
  exact he.trans ((lintegral_congr_ae hν).trans (by simp))

theorem exists_measurable_hit_envelope_quasiEverywhere_null {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {B : Set Configuration}
    (hB : MeasurableSet B) (hcap : capacity μ B = 0) :
    ∃ E : Set Path, MeasurableSet E ∧ hits B ⊆ E ∧
      QuasiEverywhere μ (fun θ => X.laws θ E = 0) := by
  have hMixed := mixedHitProbability_eq_zero_of_capacity_eq_zero_of_open_bounds X
    (openHittingBounds_of_equilibriumIdentity X (openEquilibriumIdentity_of_properAssociation hcl X)) hcap
  obtain ⟨E, hSub, hE, hE0⟩ := exists_measurable_superset_of_null hMixed
  let times (n : ℕ) : Time := ((n : Time) + 1)⁻¹
  have ht (n : ℕ) : 0 < times n := by dsimp [times]; positivity
  have ht0 : Tendsto times atTop (𝓝 0) := by
    have ht' : Tendsto (fun n : ℕ => (n : Time) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0 : Time) ≤ 1 from zero_le_one))
        (tendsto_natCast_atTop_atTop (R := Time))
    exact tendsto_inv_atTop_zero.comp ht'
  let A : Set Path := {ω | ω.val 0 ∈ Sum.inl '' B}
  let D : Set Path := A ∪ ⋃ n, pathShift (times n) ⁻¹' E
  have hA : MeasurableSet A := measurable_pathEval 0
    (measurableEmbedding_inl_configuration.measurableSet_image' hB)
  have hD : MeasurableSet D := hA.union (.iUnion fun n => measurable_pathShift (times n) hE)
  refine ⟨D, hD, ?_, ?_⟩
  · intro ω hω
    obtain ⟨t, γ, hγ, hg⟩ := (mem_hits_iff B ω).mp hω
    rcases eq_or_lt_of_le (show (0 : Time) ≤ t from bot_le) with ht' | ht'
    · subst t
      exact Or.inl ⟨γ, hγ, hg.symm⟩
    · obtain ⟨n, hn⟩ := (ht0.eventually (eventually_lt_nhds ht')).exists
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨n, hSub ?_⟩
      apply (mem_hits_iff B (pathShift (times n) ω)).mpr
      refine ⟨t - times n, γ, hγ, ?_⟩
      rw [pathShift_apply, add_tsub_cancel_of_le hn.le]
      exact hg
  · have hAt0 := X.quasiEverywhere_ae_pathEval_not_mem_capacity_null hcl 0 hB hcap
    have hShift := QuasiEverywhere.forall_countable hcl fun n =>
      quasiEverywhere_pathShift_preimage_null_of_mixed_null hcl X hE hE0 (times n) (ht n)
    refine (QuasiEverywhere.and hcl hAt0 hShift).mono ?_
    intro θ ⟨hθ0, hθs⟩
    have hA0 : X.laws θ A = 0 := by
      simpa only [A, not_not, mem_ofPred_eq] using ae_iff.mp hθ0
    exact measure_union_null hA0 (measure_iUnion_null hθs)

theorem exists_measurable_capacity_null_avoidance_step {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {B : Set Configuration}
    (hB : MeasurableSet B) (hcap : capacity μ B = 0) :
    ∃ C : Set Configuration, B ⊆ C ∧ MeasurableSet C ∧ capacity μ C = 0 ∧
      ∀ θ ∉ C, ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' B := by
  obtain ⟨E, hE, hSub, hQe⟩ := exists_measurable_hit_envelope_quasiEverywhere_null hcl X hB hcap
  let D := {θ : Configuration | X.laws θ E ≠ 0}
  have hD : MeasurableSet D := (measurableSet_eq_fun (X.laws.measurable_coe hE) measurable_const).compl
  have hDc : capacity μ D = 0 := hQe
  refine ⟨B ∪ D, subset_union_left, hB.union hD, capacity_union_eq_zero hcl hcap hDc, ?_⟩
  intro θ hθ
  have he : X.laws θ E = 0 := not_ne_iff.mp (fun hn => hθ (Or.inr hn))
  have hAvoid : ∀ᵐ ω ∂X.laws θ, ω ∉ E :=
    ae_iff.mpr (by simpa using he)
  refine hAvoid.mono fun ω hω t ht => ?_
  obtain ⟨γ, hγ, hg⟩ := ht
  exact hω (hSub ((mem_hits_iff B ω).mpr ⟨t, γ, hγ, hg.symm⟩))

/-- Every original capacity-null set has a Borel capacity-null enlargement
which every supplied associated law avoids at every time from each start
outside that enlargement. The enlargement may depend on the supplied law. -/
theorem exists_measurable_capacity_null_allTime_avoided_superset
    {μ : Law} (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ)
    {A : Set Configuration} (hA : capacity μ A = 0) :
    ∃ B : Set Configuration, A ⊆ B ∧ MeasurableSet B ∧ capacity μ B = 0 ∧
      ∀ θ ∉ B, ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' B := by
  obtain ⟨B₀, hAB, hB₀, hcap₀⟩ := exists_measurable_capacity_null_superset hcl hA
  let S := {B : Set Configuration // MeasurableSet B ∧ capacity μ B = 0}
  have hNext (B : S) : ∃ C : S, B.val ⊆ C.val ∧
      ∀ θ ∉ C.val, ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' B.val := by
    obtain ⟨C, hBC, hCm, hCc, hAvoid⟩ :=
      exists_measurable_capacity_null_avoidance_step hcl X B.property.1 B.property.2
    exact ⟨⟨C, hCm, hCc⟩, hBC, hAvoid⟩
  choose next hnext using hNext
  let B (n : ℕ) : S := next^[n] ⟨B₀, hB₀, hcap₀⟩
  have hSucc (n : ℕ) : B (n + 1) = next (B n) := Function.iterate_succ_apply' _ _ _
  let C := ⋃ n : ℕ, (B n).val
  refine ⟨C, fun θ hθ => mem_iUnion.mpr ⟨0, hAB hθ⟩,
    .iUnion fun n => (B n).property.1, capacity_iUnion_eq_zero hcl _ (fun n => (B n).property.2), ?_⟩
  intro θ hθ
  have hAvoid (n : ℕ) : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' (B n).val := by
    apply (hnext (B n)).2
    intro hn
    apply hθ
    apply mem_iUnion.mpr
    exact ⟨n + 1, hSucc n ▸ hn⟩
  filter_upwards [ae_all_iff.mpr hAvoid] with ω hω
  intro t ht
  obtain ⟨γ, hγ, hg⟩ := ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp hγ
  exact hω n t ⟨γ, hn, hg⟩

                                                                      
                                                                        
                                                   
theorem exists_measurable_allTime_good_exceptional_set
    {μ : Law} (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) :
    ∃ N : Set Configuration, MeasurableSet N ∧ capacity μ N = 0 ∧
      ∀ θ ∉ N, StartsAt X.laws θ ∧ StrongMarkovAt X.laws θ ∧
        (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) ∧
        (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' N) := by
  let good (θ : Configuration) := StartsAt X.laws θ ∧ StrongMarkovAt X.laws θ ∧
    (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery)
  have hGood : QuasiEverywhere μ good :=
    QuasiEverywhere.and hcl X.starts (QuasiEverywhere.and hcl X.strongMarkov
      (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl))
  obtain ⟨N, hSub, hN, hNc, hAvoid⟩ :=
    exists_measurable_capacity_null_allTime_avoided_superset hcl X hGood
  refine ⟨N, hN, hNc, fun θ hθ => ?_⟩
  have hg : good θ := by
    by_contra hn
    exact hθ (hSub hn)
  exact ⟨hg.1, hg.2.1, hg.2.2, hAvoid θ hθ⟩

end
end CollisionNoncollision
