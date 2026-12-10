module

public import CollisionNoncollision.FiniteFutureMarkov
public import CollisionNoncollision.PathCylinderLaw

/-! The future canonical path law at positive deterministic times. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem measurableSet_rationalLivingCylinder' (l : List ℚ) {B : ℚ → Set Configuration}
    (hB : ∀ q, MeasurableSet (B q)) : MeasurableSet (rationalLivingCylinder l B) := by
  induction l with
  | nil => simp [rationalLivingCylinder_nil]
  | cons q l ih =>
    rw [rationalLivingCylinder_cons]
    exact ((measurable_pathEval (rationalTime q))
      (measurableEmbedding_inl_configuration.measurableSet_image' (hB q))).inter ih

private theorem pathProduct_indicator (t : Time) (l : List ℚ) (B : ℚ → Set Configuration) (ω : Path) :
    pathProduct t (l.map (fun q => (rationalTime q, (B q).indicator 1))) ω =
      (rationalLivingCylinder l B).indicator (1 : Path → ℝ) (pathShift t ω) := by
  classical
  induction l with
  | nil => simp [pathProduct, rationalLivingCylinder_nil]
  | cons q l ih =>
    rw [List.map_cons, pathProduct, ih, onState_indicator, rationalLivingCylinder_cons]
    by_cases hq : (pathShift t ω).val (rationalTime q) ∈ Sum.inl '' B q <;>
      by_cases hl : pathShift t ω ∈ rationalLivingCylinder l B <;>
        simp [indicator_apply, rationalPathCoordinates, pathShift_apply] at hq ⊢ <;> simp [hq, hl]

private theorem probability_restart_of_good {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {t : Time} {θ : Configuration} (hθ : StrongMarkovAt X.laws θ)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ s, ω.val s ≠ cemetery)
    {N : Set Configuration} (hN : MeasurableSet N)
    (hAvoid : ∀ᵐ ω ∂X.laws θ, ω.val t ∉ Sum.inl '' N)
    (hRest : ∀ γ ∉ N, StrongMarkovAt X.laws γ ∧
      ∀ᵐ η ∂X.laws γ, ∀ s, η.val s ≠ cemetery) :
    (X.laws θ).map (pathShift t) = (transitionConfigurationMeasure X t θ).bind X.laws := by
  let : IsMarkovKernel X.laws := X.markov
  let ν := transitionConfigurationMeasure X t θ
  let L := (X.laws θ).map (pathShift t)
  let R := ν.bind X.laws
  have hνN : ν N = 0 := by
    change transitionConfigurationMeasure X t θ N = 0
    rw [transitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply,
      transitionStateMeasure, Measure.map_apply (measurable_pathEval t)
        (measurableEmbedding_inl_configuration.measurableSet_image' hN)]
    change X.laws θ {ω : Path | ω.val t ∈ Sum.inl '' N} = 0
    simpa only [not_not, mem_ofPred_eq] using (ae_iff.mp hAvoid)
  have hνGood : ∀ᵐ γ ∂ν, γ ∉ N :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hνN)
  have hAliveAt : ∀ᵐ ω ∂X.laws θ, ω.val t ∈ range (Sum.inl : Configuration → State) := by
    filter_upwards [hAlive] with ω hω
    cases he : ω.val t with
    | inl γ => exact mem_range_self γ
    | inr u => cases u; exact (hω t he).elim
  have hν1 : ν univ = 1 := by
    change transitionConfigurationMeasure X t θ univ = 1
    rw [transitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply,
      image_univ, transitionStateMeasure,
      Measure.map_apply (measurable_pathEval t) measurableEmbedding_inl_configuration.measurableSet_range]
    have hFull : (fun ω : Path => ω.val t) ⁻¹' range (Sum.inl : Configuration → State) =ᵐ[X.laws θ] univ :=
      hAliveAt.mono fun _ hω => by simp [hω]
    exact (measure_congr hFull).trans measure_univ
  let : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pathShift t).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ X.laws.aemeasurable]
    simpa only [measure_univ, lintegral_const, one_mul] using hν1⟩
  let E : Set Path := ⋂ q : ℚ, (fun ω => rationalPathCoordinates ω q) ⁻¹'
    range (Sum.inl : Configuration → State)
  have hE : MeasurableSet E := MeasurableSet.iInter fun q =>
    (measurable_pathEval (rationalTime q)) measurableEmbedding_inl_configuration.measurableSet_range
  have hE_iff (ω : Path) : ω ∈ E ↔ ∀ q, rationalPathCoordinates ω q ≠ cemetery := by
    rw [mem_iInter]
    apply forall_congr'
    intro q
    cases he : rationalPathCoordinates ω q with
    | inl γ => simp [he, cemetery]
    | inr u => cases u; simp [he, cemetery]
  have hLE : ∀ᵐ ω ∂L, ∀ q, rationalPathCoordinates ω q ≠ cemetery := by
    have hAE : ∀ᵐ ω ∂L, ω ∈ E := by
      apply (ae_map_iff (measurable_pathShift t).aemeasurable hE).mpr
      exact hAlive.mono fun ω hω => (hE_iff _).mpr (fun q => hω (t + rationalTime q))
    exact hAE.mono fun ω hω => (hE_iff ω).mp hω
  have hRE : ∀ᵐ ω ∂R, ∀ q, rationalPathCoordinates ω q ≠ cemetery := by
    have hAE : ∀ᵐ ω ∂R, ω ∈ E := by
      have hz : R Eᶜ = 0 := by
        rw [Measure.bind_apply hE.compl X.laws.aemeasurable]
        refine (lintegral_eq_zero_iff (X.laws.measurable_coe hE.compl)).mpr ?_
        refine hνGood.mono fun γ hγ => ae_iff.mp ?_
        exact (hRest γ hγ).2.mono fun ω hω => (hE_iff ω).mpr (fun q => hω (rationalTime q))
      exact ae_iff.mpr hz
    exact hAE.mono fun ω hω => (hE_iff ω).mp hω
  apply pathLaw_eq_of_rationalLivingCylinders hLE hRE
  intro l hl B hB
  let C := rationalLivingCylinder l B
  let f (q : ℚ) := (B q).indicator (1 : Configuration → ℝ)
  let tests := l.map (fun q => (rationalTime q, f q))
  have hC : MeasurableSet C := measurableSet_rationalLivingCylinder' l hB
  have hSort : tests.Pairwise (fun q p => p.1 ≤ q.1) := by
    rw [List.pairwise_map]
    exact hl.imp fun h => Real.toNNReal_mono (by exact_mod_cast h)
  have hM (p : CoordinateTest) (hp : p ∈ tests) : Measurable p.2 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact measurable_const.indicator (hB q)
  have hBnd (p : CoordinateTest) (hp : p ∈ tests) (x : Configuration) : p.2 x ∈ Icc 0 1 := by
    classical
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    by_cases hx : x ∈ B q <;> simp [f, hx]
  have hGood : ∀ᵐ ω ∂X.laws θ, ∀ γ, ω.val t = Sum.inl γ → StrongMarkovAt X.laws γ :=
    hAvoid.mono fun ω hω γ he => (hRest γ (fun hn => hω ⟨γ, hn, he.symm⟩)).1
  have hI := integral_shifted_pathProduct_eq X hθ t (hAlive.mono fun _ hw => hw t) hGood
    tests hSort hM hBnd
  have hp (γ : Configuration) : (∫ ω, pathProduct 0 tests ω ∂X.laws γ) = (X.laws γ C).toReal := by
    have hfun : pathProduct 0 tests = C.indicator (1 : Path → ℝ) := by
      funext ω
      have h0 : pathShift 0 ω = ω := Subtype.ext (funext fun s => by simp [pathShift_apply])
      simpa only [h0] using pathProduct_indicator 0 l B ω
    rw [hfun, integral_indicator_one hC]
    rfl
  have hLeft : (∫ ω, pathProduct t tests ω ∂X.laws θ) = (L C).toReal := by
    simp_rw [show ∀ ω, pathProduct t tests ω = C.indicator (1 : Path → ℝ) (pathShift t ω) from
      pathProduct_indicator t l B]
    have hInd : Measurable (C.indicator (1 : Path → ℝ)) := measurable_const.indicator hC
    calc
      _ = ∫ ω, C.indicator (1 : Path → ℝ) ω ∂L :=
        (integral_map (measurable_pathShift t).aemeasurable hInd.aestronglyMeasurable).symm
      _ = _ := by rw [integral_indicator_one hC]; rfl
  have hm : Measurable (fun γ => X.laws γ C) := X.laws.measurable_coe hC
  simp_rw [hp] at hI
  change (∫ ω, pathProduct t tests ω ∂X.laws θ) =
    transition X.laws t (fun γ => (X.laws γ C).toReal) θ at hI
  rw [hLeft, ← integral_transitionConfigurationMeasure X t θ hm.ennreal_toReal,
    integral_toReal hm.aemeasurable (Eventually.of_forall fun γ => measure_lt_top (X.laws γ) C),
    ← Measure.bind_apply hC X.laws.aemeasurable] at hI
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top L C) (measure_ne_top R C)).mp hI

/-- Outside a capacity-zero set of starts, shifting by any fixed positive time
has exactly the mixture of fresh laws at that time's living-state marginal. -/
theorem quasiEverywhere_pathShift_law_eq_restart {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => (X.laws θ).map (pathShift t) =
      (transitionConfigurationMeasure X t θ).bind X.laws) := by
  have hAlive := X.quasiEverywhere_ae_path_forall_ne_cemetery hcl
  let bad := {γ | ¬ (StrongMarkovAt X.laws γ ∧ ∀ᵐ ω ∂X.laws γ, ∀ s, ω.val s ≠ cemetery)}
  have hBad : (μ : Measure Configuration) bad = 0 :=
    le_antisymm ((measure_le_capacity μ bad).trans_eq (QuasiEverywhere.and hcl X.strongMarkov hAlive)) bot_le
  obtain ⟨N, hSub, hN, hN0⟩ := exists_measurable_superset_of_null hBad
  have hRest (γ : Configuration) (hγ : γ ∉ N) : StrongMarkovAt X.laws γ ∧
      ∀ᵐ ω ∂X.laws γ, ∀ s, ω.val s ≠ cemetery := by
    by_contra h
    exact hγ (hSub h)
  have hAvoid := X.quasiEverywhere_ae_pathEval_not_mem_null hcl t ht hN hN0
  exact (QuasiEverywhere.and hcl X.strongMarkov (QuasiEverywhere.and hcl hAlive hAvoid)).mono
    fun _ ⟨hM, hA, hAv⟩ => probability_restart_of_good X hM hA hN hAv hRest

private theorem lintegral_transitionConfigurationMeasure {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (t : Time) (θ : Configuration) {f : Configuration → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ γ, f γ ∂transitionConfigurationMeasure X t θ) =
      ∫⁻ ω, Sum.elim f (fun _ => 0) (ω.val t) ∂X.laws θ := by
  let ν := transitionStateMeasure X t θ
  let ι : Configuration → State := Sum.inl
  let g : State → ℝ≥0∞ := Sum.elim f (fun _ => 0)
  have hι : MeasurableEmbedding ι := measurableEmbedding_inl_configuration
  have hg : Measurable g := hf.sumElim measurable_const
  have hzero : EqOn g 0 (range ι)ᶜ := by
    intro z hz
    cases z with
    | inl γ => exact (hz (mem_range_self γ)).elim
    | inr _ => rfl
  change (∫⁻ γ, f γ ∂ν.comap ι) = ∫⁻ ω, g (ω.val t) ∂X.laws θ
  calc
    _ = ∫⁻ s, g s ∂(ν.comap ι).map ι := (lintegral_map hg hι.measurable).symm
    _ = ∫⁻ s in range ι, g s ∂ν := by rw [hι.map_comap]
    _ = ∫⁻ s, g s ∂ν := by
      have he := lintegral_add_compl (μ := ν) g hι.measurableSet_range
      rw [setLIntegral_eq_zero hι.measurableSet_range.compl hzero, add_zero] at he
      exact he
    _ = _ := lintegral_map hg (measurable_pathEval t)

theorem quasiEverywhere_hitAfterTime_eq_transition {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t)
    {A : Set Configuration} (hA : MeasurableSet (hits A)) :
    QuasiEverywhere μ (fun θ => X.laws θ (hitsAfterTime A t) =
      ∫⁻ ω, Sum.elim (hitProbability X A) (fun _ => 0) (ω.val t) ∂X.laws θ) := by
  refine (quasiEverywhere_pathShift_law_eq_restart hcl X t ht).mono fun θ hθ => ?_
  have hEq := congrArg (fun ν : Measure Path => ν (hits A)) hθ
  rw [Measure.map_apply (measurable_pathShift t) hA, pathShift_preimage_hits,
    Measure.bind_apply hA X.laws.aemeasurable] at hEq
  exact hEq.trans (lintegral_transitionConfigurationMeasure X t θ (X.laws.measurable_coe hA))

theorem futureHitMarkovIdentity_of_closable {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {A : Set Configuration} (hA : MeasurableSet (hits A)) :
    FutureHitMarkovIdentity X A := fun n =>
  quasiEverywhere_hitAfterTime_eq_transition hcl X _ (by positivity) hA

theorem quasiEverywhere_collision_polar_of_open_equilibrium {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenEquilibriumIdentity X)
    (hcap : capacity μ collision = 0) :
    QuasiEverywhere μ (fun θ => hitProbability X collision θ = 0) :=
  quasiEverywhere_collision_polar_of_open_equilibrium_and_future_identity hcl X hOpen
    (futureHitMarkovIdentity_of_closable hcl X measurableSet_hits_collision) hcap

/-- The real hitting probability is fixed in L² by each positive-time
transition. Stationarity turns its supermedian inequality into equality. -/
theorem ae_transition_hitProbability_toReal_eq {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t)
    {A : Set Configuration} (hA : MeasurableSet (hits A)) :
    (transition X.laws t (fun γ => (hitProbability X A γ).toReal)) =ᵐ[(μ : Measure Configuration)]
      fun γ => (hitProbability X A γ).toReal := by
  let : IsMarkovKernel X.laws := X.markov
  let f (γ : Configuration) := (hitProbability X A γ).toReal
  have hM : Measurable (hitProbability X A) := X.laws.measurable_coe hA
  have hf : Measurable f := hM.ennreal_toReal
  have h01 (γ : Configuration) : f γ ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact prob_le_one)⟩
  have hLE : transition X.laws t f ≤ᵐ[(μ : Measure Configuration)] f := by
    refine (ae_of_quasiEverywhere (quasiEverywhere_pathShift_law_eq_restart hcl X t ht)).mono ?_
    intro θ hθ
    have hEq := congrArg (fun ν : Measure Path => ν (hits A)) hθ
    rw [Measure.map_apply (measurable_pathShift t) hA, pathShift_preimage_hits,
      Measure.bind_apply hA X.laws.aemeasurable] at hEq
    have hT : transition X.laws t f θ = (X.laws θ (hitsAfterTime A t)).toReal := by
      rw [← integral_transitionConfigurationMeasure X t θ hf]
      exact (integral_toReal hM.aemeasurable (Eventually.of_forall fun γ => measure_lt_top _ _)).trans
        (congrArg ENNReal.toReal hEq.symm)
    rw [hT]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono (fun ω ⟨s, _, γ, hγ, he⟩ => (mem_hits_iff A ω).mpr ⟨s, γ, hγ, he.symm⟩)
  have integrable_of_Icc {g : Configuration → ℝ} (hg : Measurable g)
      (h : ∀ γ, g γ ∈ Icc 0 1) : Integrable g (μ : Measure Configuration) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun γ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (h γ).1] using (h γ).2)
  exact (integral_eq_iff_of_ae_le
    (integrable_of_Icc (measurable_transition X.laws t hf) (fun θ => transition_mem_Icc X θ hf zero_le_one h01 t))
    (integrable_of_Icc hf h01) hLE).mp
      (X.integral_transition_eq hcl t hf (isCompact_Icc.isBounded.subset (range_subset_iff.mpr h01)))

end

end CollisionNoncollision

end
