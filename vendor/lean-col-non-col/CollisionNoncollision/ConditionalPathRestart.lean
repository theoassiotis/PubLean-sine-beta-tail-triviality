module

public import CollisionNoncollision.ConditionalPathRestartFinite

/-! Conditional deterministic restart on the full canonical path sigma-field. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

theorem finitePathLaw_eq_of_rationalLivingCylinders {ν ρ : Measure Path}
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ∀ᵐ ω ∂ν, ∀ q, rationalPathCoordinates ω q ≠ cemetery)
    (hρ : ∀ᵐ ω ∂ρ, ∀ q, rationalPathCoordinates ω q ≠ cemetery)
    (h : ∀ (l : List ℚ), l.Pairwise (fun p q => q ≤ p) →
      ∀ (B : ℚ → Set Configuration), (∀ q, MeasurableSet (B q)) →
        ν (rationalLivingCylinder l B) = ρ (rationalLivingCylinder l B)) :
    ν = ρ := by
  have hm : ν univ = ρ univ := by
    simpa only [rationalLivingCylinder_nil] using h [] (by simp) (fun _ => univ)
      (fun _ => MeasurableSet.univ)
  by_cases hz : ν univ = 0
  · have hn : ν = 0 := Measure.measure_univ_eq_zero.mp hz
    have hr : ρ = 0 := Measure.measure_univ_eq_zero.mp (hm.symm.trans hz)
    exact hn.trans hr.symm
  let c := (ν univ)⁻¹
  let : IsProbabilityMeasure (c • ν) := ⟨by
    simp only [Measure.smul_apply, smul_eq_mul, c]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top _ _)⟩
  let : IsProbabilityMeasure (c • ρ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ← hm]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top _ _)⟩
  have he : c • ν = c • ρ := pathLaw_eq_of_rationalLivingCylinders
    (Measure.ae_smul_measure hν c) (Measure.ae_smul_measure hρ c)
    (fun l hl B hB => by simp only [Measure.smul_apply, h l hl B hB])
  have hc := congrArg (fun m : Measure Path => (ν univ) • m) he
  simpa only [smul_smul, c, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul] using hc

def restrictedTransitionConfigurationMeasure {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (t : Time) (θ : Configuration) (A : Set Path) : Measure Configuration :=
  (((X.laws θ).restrict A).map (fun ω : Path => ω.val t)).comap Sum.inl

instance {μ : Law} (X : ProperlyAssociatedDiffusion μ) (t : Time) (θ : Configuration)
    (A : Set Path) : IsFiniteMeasure (restrictedTransitionConfigurationMeasure X t θ A) := by
  let : IsMarkovKernel X.laws := X.markov
  unfold restrictedTransitionConfigurationMeasure
  infer_instance

theorem integral_restrictedTransitionConfigurationMeasure {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (θ : Configuration) (A : Set Path)
    {f : Configuration → ℝ} (hf : Measurable f) :
    (∫ γ, f γ ∂restrictedTransitionConfigurationMeasure X t θ A) =
      ∫ ω in A, onState f (ω.val t) ∂X.laws θ := by
  have hmeas : Measurable (onState f) := hf.sumElim measurable_const
  let ν := ((X.laws θ).restrict A).map (fun ω : Path => ω.val t)
  let ι : Configuration → State := Sum.inl
  have hι : MeasurableEmbedding ι := measurableEmbedding_inl_configuration
  change (∫ γ, f γ ∂ν.comap ι) = _
  calc
    _ = ∫ s, onState f s ∂((ν.comap ι).map ι) :=
      (integral_map hι.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ s in range ι, onState f s ∂ν := by rw [hι.map_comap]
    _ = ∫ s, onState f s ∂ν := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      cases s with
      | inl γ => exact (hs (mem_range_self γ)).elim
      | inr _ => rfl
    _ = _ := integral_map (measurable_pathEval t).aemeasurable hmeas.aestronglyMeasurable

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

theorem conditional_restart_of_good {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {t : Time} {θ : Configuration} (hθ : StrongMarkovAt X.laws θ)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ s, ω.val s ≠ cemetery)
    {N : Set Configuration} (hN : MeasurableSet N)
    (hAvoid : ∀ᵐ ω ∂X.laws θ, ω.val t ∉ Sum.inl '' N)
    {A : Set Path} (hA : MeasurableSet[pathFiltration t] A)
    (hRest : ∀ γ ∉ N, StrongMarkovAt X.laws γ ∧
      ∀ᵐ η ∂X.laws γ, ∀ s, η.val s ≠ cemetery) :
    ((X.laws θ).restrict A).map (pathShift t) =
      (restrictedTransitionConfigurationMeasure X t θ A).bind X.laws := by
  let : IsMarkovKernel X.laws := X.markov
  have hA0 : MeasurableSet A := pathFiltration_le t A hA
  let ν := restrictedTransitionConfigurationMeasure X t θ A
  let L := ((X.laws θ).restrict A).map (pathShift t)
  let R := ν.bind X.laws
  have hνN : ν N = 0 := by
    change restrictedTransitionConfigurationMeasure X t θ A N = 0
    rw [restrictedTransitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply,
      Measure.map_apply (measurable_pathEval t)
        (measurableEmbedding_inl_configuration.measurableSet_image' hN)]
    change (X.laws θ).restrict A {ω : Path | ω.val t ∈ Sum.inl '' N} = 0
    simpa only [not_not, mem_ofPred_eq] using (ae_iff.mp (ae_restrict_of_ae hAvoid))
  have hνGood : ∀ᵐ γ ∂ν, γ ∉ N :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hνN)
  have hAliveAt : ∀ᵐ ω ∂X.laws θ, ω.val t ∈ range (Sum.inl : Configuration → State) := by
    filter_upwards [hAlive] with ω hω
    cases he : ω.val t with
    | inl γ => exact mem_range_self γ
    | inr u => cases u; exact (hω t he).elim
  let : IsFiniteMeasure L := by dsimp [L]; infer_instance
  let : IsFiniteMeasure R := by dsimp [R]; infer_instance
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
      exact (ae_restrict_of_ae hAlive).mono fun ω hω => (hE_iff _).mpr (fun q => hω (t + rationalTime q))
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
  apply finitePathLaw_eq_of_rationalLivingCylinders hLE hRE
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
  have hI := integral_weighted_shifted_pathProduct_eq X hθ t (hAlive.mono fun _ hw => hw t) hGood
    (w := A.indicator (1 : Path → ℝ)) (measurable_const.indicator hA)
    (fun ω => by
      classical
      by_cases hω : ω ∈ A <;> simp [hω]) tests hSort hM hBnd
  have hInd (g : Path → ℝ) : (fun ω => A.indicator (1 : Path → ℝ) ω * g ω) = A.indicator g := by
    classical
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hInd, integral_indicator hA0, hInd, integral_indicator hA0] at hI
  have hp (γ : Configuration) : (∫ ω, pathProduct 0 tests ω ∂X.laws γ) = (X.laws γ C).toReal := by
    have hfun : pathProduct 0 tests = C.indicator (1 : Path → ℝ) := by
      funext ω
      have h0 : pathShift 0 ω = ω := Subtype.ext (funext fun s => by simp [pathShift_apply])
      simpa only [h0] using pathProduct_indicator 0 l B ω
    rw [hfun, integral_indicator_one hC]
    rfl
  have hLeft : (∫ ω in A, pathProduct t tests ω ∂X.laws θ) = (L C).toReal := by
    simp_rw [show ∀ ω, pathProduct t tests ω = C.indicator (1 : Path → ℝ) (pathShift t ω) from
      pathProduct_indicator t l B]
    have hInd : Measurable (C.indicator (1 : Path → ℝ)) := measurable_const.indicator hC
    calc
      _ = ∫ ω, C.indicator (1 : Path → ℝ) ω ∂L :=
        (integral_map (measurable_pathShift t).aemeasurable hInd.aestronglyMeasurable).symm
      _ = _ := by rw [integral_indicator_one hC]; rfl
  have hm : Measurable (fun γ => X.laws γ C) := X.laws.measurable_coe hC
  simp_rw [hp] at hI
  change (∫ ω in A, pathProduct t tests ω ∂X.laws θ) =
    ∫ ω in A, onState (fun γ => (X.laws γ C).toReal) (ω.val t) ∂X.laws θ at hI
  rw [hLeft, ← integral_restrictedTransitionConfigurationMeasure X t θ A hm.ennreal_toReal,
    integral_toReal hm.aemeasurable (Eventually.of_forall fun γ => measure_lt_top (X.laws γ) C),
    ← Measure.bind_apply hC X.laws.aemeasurable] at hI
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top L C) (measure_ne_top R C)).mp hI


/-- Outside a capacity-zero set of starts, shifting by any fixed positive time
has exactly the mixture of fresh laws at that time's living-state marginal. -/
theorem quasiEverywhere_conditional_pathShift_law_eq_restart {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => ∀ (A : Set Path), MeasurableSet[pathFiltration t] A →
      ((X.laws θ).restrict A).map (pathShift t) =
        (restrictedTransitionConfigurationMeasure X t θ A).bind X.laws) := by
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
    fun _ ⟨hM, hA, hAv⟩ _ hPast => conditional_restart_of_good X hM hA hN hAv hPast hRest


/-- Conditional future hitting, for every event measurable up to the restart time. -/
theorem quasiEverywhere_conditional_hitAfterTime_eq_integral {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t)
    {B : Set Configuration} (hB : MeasurableSet (hits B)) :
    QuasiEverywhere μ (fun θ => ∀ (A : Set Path), MeasurableSet[pathFiltration t] A →
      (X.laws θ (A ∩ hitsAfterTime B t)).toReal =
        ∫ ω in A, onState (fun γ => (hitProbability X B γ).toReal) (ω.val t) ∂X.laws θ) := by
  let : IsMarkovKernel X.laws := X.markov
  refine (quasiEverywhere_conditional_pathShift_law_eq_restart hcl X t ht).mono ?_
  intro θ hθ A hA
  have hA0 : MeasurableSet A := pathFiltration_le t A hA
  have he := congrArg (fun ν : Measure Path => ν (hits B)) (hθ A hA)
  rw [Measure.map_apply (measurable_pathShift t) hB, pathShift_preimage_hits,
    Measure.restrict_apply (by
      rw [← pathShift_preimage_hits B t]
      exact measurable_pathShift t hB), inter_comm,
    Measure.bind_apply hB X.laws.aemeasurable] at he
  change (X.laws θ (A ∩ hitsAfterTime B t)).toReal =
    ∫ ω in A, onState (fun γ => (X.laws γ (hits B)).toReal) (ω.val t) ∂X.laws θ
  rw [integral_restrictedTransitionConfigurationMeasure X t θ A
    (X.laws.measurable_coe hB).ennreal_toReal |>.symm]
  exact (congrArg ENNReal.toReal he).trans
    (integral_toReal (X.laws.measurable_coe hB).aemeasurable
      (Eventually.of_forall fun γ => measure_lt_top _ _)).symm

end
end CollisionNoncollision

end
