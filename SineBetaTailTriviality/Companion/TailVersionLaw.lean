module

public import SineBetaTailTriviality.Companion.CanonicalPathMap
public import SineBetaTailTriviality.Companion.TailQuasiContinuityBridge
public import CollisionNoncollision.ContinuousTestDetermining
public import CollisionNoncollision.DeterministicMarkov
public import CollisionNoncollision.PathCylinderLaw
public import CollisionNoncollision.PathExceptionalAvoidance
public import CollisionNoncollision.TransitionMeasures

/-! Bounded deterministic-time adaptation of
`CollisionNoncollision.AssociatedPathUniqueness`. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section

private theorem tailPathToCanonical_at (w : SineBetaTailTriviality.ConfigurationPath) (t : Time) :
    (tailPathToCanonical w).val t = Sum.inl (w.at t) := rfl

private theorem tailPathKernelIntoReceiving_apply {μ : Law}
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (θ : Configuration) :
    tailPathKernelIntoReceiving Y θ = (Y.law θ).map tailPathToCanonical :=
  Kernel.map_apply Y.law measurable_tailPathToCanonical θ

private instance {μ : Law} (Y : SineBetaTailTriviality.PaperDiffusion μ) :
    IsMarkovKernel (tailPathKernelIntoReceiving Y) := by
  let : IsMarkovKernel Y.law := Y.probability
  exact Kernel.IsMarkovKernel.map Y.law measurable_tailPathToCanonical

/-- On embedded living paths, the companion transition is the original tail transition. -/
theorem transition_tailPathKernelIntoReceiving {μ : Law}
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (t : Time) {g : Configuration → ℝ} (hg : Measurable g)
    (θ : Configuration) :
    transition (tailPathKernelIntoReceiving Y) t g θ = ∫ w, g (w.at t) ∂Y.law θ := by
  unfold transition
  rw [tailPathKernelIntoReceiving_apply]
  have hf : Measurable (fun ω : Path => onState g (ω.val t)) :=
    (hg.sumElim measurable_const).comp (measurable_pathEval t)
  exact integral_map measurable_tailPathToCanonical.aemeasurable hf.aestronglyMeasurable

private theorem tailPastSigma_mono : Monotone SineBetaTailTriviality.pastSigma := by
  intro s t hst
  unfold SineBetaTailTriviality.pastSigma
  apply iSup_le
  intro r
  exact le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl

private theorem tailPastSigma_le (t : Time) :
    SineBetaTailTriviality.pastSigma t ≤ (inferInstance : MeasurableSpace SineBetaTailTriviality.ConfigurationPath) := by
  apply iSup_le
  intro s
  exact measurable_iff_comap_le.mp (SineBetaTailTriviality.measurable_configurationPath_at s.val)

private theorem tailPathToCanonical_past_measurable (t : Time) :
    @Measurable SineBetaTailTriviality.ConfigurationPath Path
      (SineBetaTailTriviality.pastSigma t) (pathFiltration t) tailPathToCanonical := by
  apply measurable_iff_comap_le.mpr
  unfold pathFiltration
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro r
  rw [MeasurableSpace.comap_comp]
  have hEval : @Measurable SineBetaTailTriviality.ConfigurationPath Configuration
      (SineBetaTailTriviality.pastSigma t) inferInstance (fun w => w.at r.val) :=
    measurable_iff_comap_le.mpr (le_iSup (fun u : Iic t =>
      MeasurableSpace.comap (fun w : SineBetaTailTriviality.ConfigurationPath => w.at u.val)
        (inferInstance : MeasurableSpace Configuration)) r)
  exact measurable_iff_comap_le.mp (measurable_inl.comp hEval)

private theorem tail_isBoundedStoppingTime_const (t : Time) :
    SineBetaTailTriviality.IsBoundedStoppingTime (fun _ => t) := by
  refine ⟨⟨t, fun _ => le_rfl⟩, fun s => ?_⟩
  by_cases hts : t ≤ s
  · simpa only [hts, ofPred_true] using
      (@MeasurableSet.univ SineBetaTailTriviality.ConfigurationPath (SineBetaTailTriviality.pastSigma s))
  · simpa only [hts, ofPred_false] using
      (@MeasurableSet.empty SineBetaTailTriviality.ConfigurationPath (SineBetaTailTriviality.pastSigma s))

private theorem tail_isMeasurableAtStoppingTime_const {t : Time}
    {H : SineBetaTailTriviality.ConfigurationPath → ℝ}
    (hH : @Measurable SineBetaTailTriviality.ConfigurationPath ℝ
      (SineBetaTailTriviality.pastSigma t) inferInstance H) :
    SineBetaTailTriviality.IsMeasurableAtStoppingTime (fun _ => t) H := by
  intro s B hB
  by_cases hts : t ≤ s
  · simpa only [hts, ofPred_true, univ_inter] using tailPastSigma_mono hts _ (hH hB)
  · simpa only [hts, ofPred_false, empty_inter] using
      (@MeasurableSet.empty SineBetaTailTriviality.ConfigurationPath (SineBetaTailTriviality.pastSigma s))

private def VersionDeterministicMarkovAt (P : PathKernel) (θ : Configuration) : Prop :=
  ∀ (t s : Time) (A : Set Path), @MeasurableSet Path (pathFiltration t) A →
    ∀ (g : Configuration → ℝ), Measurable g → Bornology.IsBounded (range g) →
      (∫ ω in A, onState g (ω.val (t + s)) ∂P θ) =
        ∫ ω in A, onState (transition P s g) (ω.val t) ∂P θ

private theorem tailPathKernelIntoReceiving_deterministicMarkov {μ : Law}
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (θ : Configuration) (hθ : θ ∉ Y.exceptional) :
    VersionDeterministicMarkovAt (tailPathKernelIntoReceiving Y) θ := by
  intro t s A hA g hg hgb
  let A' := tailPathToCanonical ⁻¹' A
  have hA' : @MeasurableSet SineBetaTailTriviality.ConfigurationPath
      (SineBetaTailTriviality.pastSigma t) A' := tailPathToCanonical_past_measurable t hA
  have hAm : MeasurableSet A := pathFiltration_le t _ hA
  have hA'm : MeasurableSet A' := tailPastSigma_le t _ hA'
  let H := A'.indicator (1 : SineBetaTailTriviality.ConfigurationPath → ℝ)
  have hH : @Measurable SineBetaTailTriviality.ConfigurationPath ℝ
      (SineBetaTailTriviality.pastSigma t) inferInstance H := by
    let : MeasurableSpace SineBetaTailTriviality.ConfigurationPath := SineBetaTailTriviality.pastSigma t
    exact measurable_const.indicator hA'
  have hHb : Bornology.IsBounded (range H) := by
    apply ((Set.finite_singleton (1 : ℝ)).insert 0).isBounded.subset
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ A' <;> simp [H, hw]
  have hM := Y.strongMarkov θ hθ (fun _ => t) (tail_isBoundedStoppingTime_const t) s H g
    (tail_isMeasurableAtStoppingTime_const hH) hHb hg hgb
  have hInd (f : SineBetaTailTriviality.ConfigurationPath → ℝ) :
      (fun w => H w * f w) = A'.indicator f := by
    funext w
    by_cases hw : w ∈ A' <;> simp [H, hw]
  simp_rw [hInd, integral_indicator hA'm] at hM
  have hFutureMeas : Measurable (fun ω : Path => onState g (ω.val (t + s))) :=
    (hg.sumElim measurable_const).comp (measurable_pathEval (t + s))
  have hPastMeas : Measurable (fun ω : Path =>
      onState (transition (tailPathKernelIntoReceiving Y) s g) (ω.val t)) :=
    ((measurable_transition _ s hg).sumElim measurable_const).comp (measurable_pathEval t)
  rw [tailPathKernelIntoReceiving_apply, Measure.restrict_map measurable_tailPathToCanonical hAm]
  rw [integral_map measurable_tailPathToCanonical.aemeasurable hFutureMeas.aestronglyMeasurable,
    integral_map measurable_tailPathToCanonical.aemeasurable hPastMeas.aestronglyMeasurable]
  change (∫ w in A', g (w.at (t + s)) ∂Y.law θ) =
    ∫ w in A', transition (tailPathKernelIntoReceiving Y) s g (w.at t) ∂Y.law θ
  simp_rw [transition_tailPathKernelIntoReceiving Y s hg]
  exact hM

private theorem probability_version_future {P : PathKernel} {θ : Configuration}
    (hMarkov : VersionDeterministicMarkovAt P θ) (t s : Time) {A : Set Path}
    (hA : @MeasurableSet Path (pathFiltration t) A) {B : Set Configuration}
    (hB : MeasurableSet B) :
    (P θ (A ∩ {ω : Path | ω.val (t + s) ∈ Sum.inl '' B})).toReal =
      ∫ ω in A, onState (transition P s (B.indicator (1 : Configuration → ℝ))) (ω.val t) ∂P θ := by
  have hbounded : Bornology.IsBounded (range (B.indicator (1 : Configuration → ℝ))) := by
    apply ((Set.finite_singleton (1 : ℝ)).insert 0).isBounded.subset
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B <;> simp [hx]
  have hEq := hMarkov t s A hA (B.indicator (1 : Configuration → ℝ))
    (measurable_const.indicator hB) hbounded
  let E := {ω : Path | ω.val (t + s) ∈ Sum.inl '' B}
  have hE : MeasurableSet E := (measurable_pathEval (t + s))
    (measurableEmbedding_inl_configuration.measurableSet_image' hB)
  have hfun : (fun ω : Path => onState (B.indicator (1 : Configuration → ℝ)) (ω.val (t + s))) =
      E.indicator (1 : Path → ℝ) := by
    funext ω
    rw [onState_indicator]
    by_cases hω : ω.val (t + s) ∈ Sum.inl '' B
    · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ E from hω)]; rfl
    · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ E from hω)]
  rw [hfun, integral_indicator_one hE] at hEq
  change (((P θ).restrict A) E).toReal = _ at hEq
  rwa [Measure.restrict_apply hE, inter_comm E A] at hEq

private theorem rationalTime_mono_for_versions : Monotone rationalTime :=
  fun _ _ h => Real.toNNReal_mono (by exact_mod_cast h)

private theorem measurableSet_versionCylinder_in_past {t : Time} (l : List ℚ)
    {B : ℚ → Set Configuration} (hB : ∀ q, MeasurableSet (B q))
    (ht : ∀ q ∈ l, rationalTime q ≤ t) :
    @MeasurableSet Path (pathFiltration t) (rationalLivingCylinder l B) := by
  have hEq : rationalLivingCylinder l B = ⋂ q : {j // j ∈ l},
      (fun ω => rationalPathCoordinates ω q.val) ⁻¹' (Sum.inl '' B q.val) := by
    ext ω
    simp [rationalLivingCylinder]
  rw [hEq]
  let : MeasurableSpace Path := pathFiltration t
  exact .iInter fun q => measurableSet_past_coordinate (ht q.val q.property)
    (measurableEmbedding_inl_configuration.measurableSet_image' (hB q.val))

private theorem versionCylinder_inter_coordinate (p : ℚ) (l : List ℚ)
    (D : ℚ → Set Configuration) (B : Set Configuration) :
    rationalLivingCylinder (p :: l) (fun q => if q = p then D q ∩ B else D q) =
      rationalLivingCylinder (p :: l) D ∩
        {ω | rationalPathCoordinates ω p ∈ Sum.inl '' B} := by
  ext ω
  constructor
  · intro h
    have hp : rationalPathCoordinates ω p ∈ Sum.inl '' (D p ∩ B) := by
      simpa using h p (List.mem_cons_self ..)
    obtain ⟨γ, hγ, heγ⟩ := hp
    refine ⟨fun q hq => ?_, ⟨γ, hγ.2, heγ⟩⟩
    by_cases he : q = p
    · subst q
      exact ⟨γ, hγ.1, heγ⟩
    · simpa only [ite_eq_right he] using h q hq
  · rintro ⟨hD, hB⟩ q hq
    by_cases he : q = p
    · subst q
      obtain ⟨γ, hγ, heγ⟩ := hD p hq
      obtain ⟨δ, hδ, heδ⟩ := hB
      have he : δ = γ := Sum.inl_injective (heδ.trans heγ.symm)
      subst δ
      have hm : rationalPathCoordinates ω p ∈ Sum.inl '' (D p ∩ B) := ⟨γ, ⟨hγ, hδ⟩, heγ⟩
      simpa using hm
    · simpa only [ite_eq_right he] using hD q hq

private theorem versionStateMeasure_eq_of_living_values {ν ρ : Measure State}
    (hν : ∀ᵐ z ∂ν, z ∈ range (Sum.inl : Configuration → State))
    (hρ : ∀ᵐ z ∂ρ, z ∈ range (Sum.inl : Configuration → State))
    (he : ∀ B : Set Configuration, MeasurableSet B → ν (Sum.inl '' B) = ρ (Sum.inl '' B)) : ν = ρ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hν, ← Measure.restrict_eq_self_of_ae_mem hρ]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← image_preimage_eq_inter_range]
  exact he _ (measurable_inl hA)

private def versionMarginal (P : PathKernel) (t : Time) (θ : Configuration) : Measure State :=
  (P θ).map (fun ω => ω.val t)

private instance (P : PathKernel) [IsMarkovKernel P] (t : Time) (θ : Configuration) :
    IsProbabilityMeasure (versionMarginal P t θ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pathEval t).aemeasurable).mpr inferInstance

private theorem version_integral_onState_eq {P Q : PathKernel} {t : Time} {θ : Configuration}
    (h : versionMarginal P t θ = versionMarginal Q t θ)
    {f : Configuration → ℝ} (hf : Measurable f) : transition P t f θ = transition Q t f θ := by
  have hg : Measurable (onState f) := hf.sumElim measurable_const
  have hMap (Z : PathKernel) :
      (∫ s, onState f s ∂versionMarginal Z t θ) = transition Z t f θ :=
    integral_map (measurable_pathEval t).aemeasurable hg.aestronglyMeasurable
  rw [← hMap P, ← hMap Q, h]

/-- The cylinder comparison uses a bounded deterministic Markov identity and
one-time transition agreement on the countable family of rational time differences. -/
private theorem version_rationalLivingCylinders_eq
    (P Q : PathKernel) [IsMarkovKernel P] [IsMarkovKernel Q] (θ : Configuration) (N : Set Configuration)
    (hEq : ∀ γ ∉ N, ∀ p q : ℚ,
      versionMarginal P (rationalTime q - rationalTime p) γ =
        versionMarginal Q (rationalTime q - rationalTime p) γ)
    (hθ : θ ∉ N) (hP : VersionDeterministicMarkovAt P θ) (hQ : VersionDeterministicMarkovAt Q θ)
    (hAliveP : ∀ᵐ ω ∂P θ, ∀ q : ℚ, rationalPathCoordinates ω q ≠ cemetery)
    (hAliveQ : ∀ᵐ ω ∂Q θ, ∀ q : ℚ, rationalPathCoordinates ω q ≠ cemetery)
    (hAvoidP : ∀ᵐ ω ∂P θ, ∀ q : ℚ, rationalPathCoordinates ω q ∉ Sum.inl '' N) :
    ∀ (l : List ℚ), l.Pairwise (fun p q => q ≤ p) →
      ∀ (D : ℚ → Set Configuration), (∀ q, MeasurableSet (D q)) →
        P θ (rationalLivingCylinder l D) = Q θ (rationalLivingCylinder l D) := by
  intro l
  induction l with
  | nil => intro _ D _; rw [rationalLivingCylinder_nil]; simp
  | cons q l ih =>
    intro hsort D hD
    cases l with
    | nil =>
      have h := congrArg (fun m : Measure State => m (Sum.inl '' D q)) (hEq θ hθ 0 q)
      rw [show rationalTime q - rationalTime 0 = rationalTime q by simp [rationalTime]] at h
      rw [rationalLivingCylinder_cons, rationalLivingCylinder_nil, inter_univ]
      simpa only [rationalPathCoordinates, versionMarginal, Measure.map_apply (measurable_pathEval (rationalTime q))
        (measurableEmbedding_inl_configuration.measurableSet_image' (hD q))] using h
    | cons p l =>
      let t := rationalTime p
      let s := rationalTime q - t
      have hs : t + s = rationalTime q :=
        add_tsub_cancel_of_le (rationalTime_mono_for_versions ((List.pairwise_cons.mp hsort).1 p (List.mem_cons_self ..)))
      let A := rationalLivingCylinder (p :: l) D
      have hPast : @MeasurableSet Path (pathFiltration t) A :=
        measurableSet_versionCylinder_in_past (p :: l) hD (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_rfl
          · exact rationalTime_mono_for_versions ((List.pairwise_cons.mp hsort.tail).1 r hr))
      let pastMeasure (Z : PathKernel) := ((Z θ).restrict A).map (fun ω => ω.val t)
      have hLiving (Z : PathKernel) (hLive : ∀ᵐ ω ∂Z θ, ∀ q : ℚ, rationalPathCoordinates ω q ≠ cemetery) :
          ∀ᵐ z ∂pastMeasure Z, z ∈ range (Sum.inl : Configuration → State) := by
        apply (ae_map_iff (measurable_pathEval t).aemeasurable
          measurableEmbedding_inl_configuration.measurableSet_range).mpr
        filter_upwards [ae_mono Measure.restrict_le_self hLive] with ω hw
        cases he : ω.val t with
        | inl γ => exact mem_range_self γ
        | inr u => cases u; exact (hw p he).elim
      have hPastApply (Z : PathKernel) (B : Set Configuration) (hB : MeasurableSet B) :
          pastMeasure Z (Sum.inl '' B) =
            Z θ (rationalLivingCylinder (p :: l) (fun r => if r = p then D r ∩ B else D r)) := by
        rw [versionCylinder_inter_coordinate]
        have he := measurableEmbedding_inl_configuration.measurableSet_image' hB
        rw [Measure.map_apply (measurable_pathEval t) he,
          Measure.restrict_apply ((measurable_pathEval t) he), inter_comm]
        rfl
      have hM : pastMeasure P = pastMeasure Q := by
        apply versionStateMeasure_eq_of_living_values (hLiving P hAliveP) (hLiving Q hAliveQ)
        intro B hB
        rw [hPastApply P B hB, hPastApply Q B hB]
        apply ih hsort.tail
        intro r
        by_cases hr : r = p <;> simp [hr, hD, hB]
      let f : Configuration → ℝ := (D q).indicator 1
      have hf : Measurable f := measurable_const.indicator (hD q)
      let obs (Z : PathKernel) := onState (transition Z s f)
      have hObs (Z : PathKernel) : Measurable (obs Z) :=
        (measurable_transition Z s hf).sumElim measurable_const
      have hI (Z : PathKernel) (hZ : VersionDeterministicMarkovAt Z θ) :
          (Z θ (rationalLivingCylinder (q :: p :: l) D)).toReal =
            ∫ z, obs Z z ∂pastMeasure Z := by
        have hScr := probability_version_future hZ t s hPast (hD q)
        rw [hs] at hScr
        rw [rationalLivingCylinder_cons, inter_comm]
        refine hScr.trans ?_
        exact (integral_map (measurable_pathEval t).aemeasurable (hObs Z).aestronglyMeasurable).symm
      have hInt : (∫ z, obs P z ∂pastMeasure P) = ∫ z, obs Q z ∂pastMeasure P := by
        rw [integral_map (measurable_pathEval t).aemeasurable (hObs P).aestronglyMeasurable,
          integral_map (measurable_pathEval t).aemeasurable (hObs Q).aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [ae_mono Measure.restrict_le_self hAvoidP] with ω hw
        cases hz : ω.val t with
        | inl γ =>
          have hg : γ ∉ N := fun h => hw p ⟨γ, h, hz.symm⟩
          exact version_integral_onState_eq (hEq γ hg p q) hf
        | inr _ => rfl
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [hI P hP, hI Q hQ, ← hM]
      exact hInt

private theorem tail_outside_exceptional {μ : Law} (hcl : Closable μ)
    (Y : SineBetaTailTriviality.PaperDiffusion μ) : QuasiEverywhere μ (fun θ => θ ∉ Y.exceptional) := by
  apply (tail_quasiEverywhere_iff_receiving hcl _).mp
  simpa only [SineBetaTailTriviality.QuasiEverywhere, not_not, ofPred_mem_eq] using Y.exceptional_capacity

private theorem tail_transition_zero {μ : Law} (Y : SineBetaTailTriviality.PaperDiffusion μ)
    {θ : Configuration} (hθ : θ ∉ Y.exceptional) {g : Configuration → ℝ} (hg : Measurable g) :
    transition (tailPathKernelIntoReceiving Y) 0 g θ = g θ := by
  let : IsMarkovKernel Y.law := Y.probability
  rw [transition_tailPathKernelIntoReceiving Y 0 hg]
  rw [integral_congr_ae ((Y.starts θ hθ).mono fun _ hw => congrArg g hw)]
  simp

private theorem receiving_transition_zero {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {θ : Configuration} (hθ : StartsAt X.laws θ) (g : Configuration → ℝ) :
    transition X.laws 0 g θ = g θ := by
  let : IsMarkovKernel X.laws := X.markov
  unfold transition
  have hEq : (fun ω : Path => onState g (ω.val 0)) =ᵐ[X.laws θ] fun _ => g θ :=
    hθ.mono fun _ hw => congrArg (onState g) hw
  rw [integral_congr_ae hEq]
  simp

private theorem integral_versionMarginal_comap (P : PathKernel) (t : Time) (θ : Configuration)
    {g : Configuration → ℝ} (hg : Measurable g) :
    ∫ γ, g γ ∂(versionMarginal P t θ).comap Sum.inl = transition P t g θ := by
  rw [← integral_onState_eq_integral_comap _ hg, versionMarginal]
  exact integral_map (measurable_pathEval t).aemeasurable (hg.sumElim measurable_const).aestronglyMeasurable

private instance (P : PathKernel) [IsMarkovKernel P] (t : Time) (θ : Configuration) :
    IsFiniteMeasure ((versionMarginal P t θ).comap Sum.inl : Measure Configuration) := by
  constructor
  rw [measurableEmbedding_inl_configuration.comap_apply]
  exact measure_lt_top _ _

private theorem tail_transition_eq_quasiEverywhere {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ)
    (hXAction : ∀ (t : Time) (g : Configuration → ℝ), Measurable g →
      ∀ hgLp : MemLp g 2 (μ : Measure Configuration),
        transition X.laws t g =ᵐ[(μ : Measure Configuration)]
          (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ))
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (hYAction : ∀ t, Y.apply t = formSemigroup μ t)
    (t : Time) {g : Configuration → ℝ} (hg : Measurable g)
    (hgLp : MemLp g 2 (μ : Measure Configuration)) (hgb : Bornology.IsBounded (range g)) :
    QuasiEverywhere μ (fun θ => transition X.laws t g θ =
      transition (tailPathKernelIntoReceiving Y) t g θ) := by
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from zero_le) with h0 | ht
  · subst t
    exact (QuasiEverywhere.and hcl X.starts (tail_outside_exceptional hcl Y)).mono fun θ hθ =>
      (receiving_transition_zero X hθ.1 g).trans (tail_transition_zero Y hθ.2 hg).symm
  have hFun : transition (tailPathKernelIntoReceiving Y) t g =
      fun θ => ∫ w, g (w.at t) ∂Y.law θ := funext (transition_tailPathKernelIntoReceiving Y t hg)
  have hy : QuasiContinuous μ (transition (tailPathKernelIntoReceiving Y) t g) := by
    rw [hFun]
    exact receiving_quasiContinuous_of_tail hcl (Y.quasiContinuousTransition t ht g hg hgb)
  have hAeY : transition (tailPathKernelIntoReceiving Y) t g =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ) := by
    rw [hFun, ← hYAction t]
    exact Y.representsSemigroup t g hgLp hg hgb
  exact QuasiContinuous.quasiEverywhere_eq_of_ae_eq hcl (X.proper t ht g hg hgLp) hy
    ((hXAction t g hg hgLp).trans hAeY.symm)

private theorem tail_rationalGapMarginal_eq_quasiEverywhere {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ)
    (hXAction : ∀ (t : Time) (g : Configuration → ℝ), Measurable g →
      ∀ hgLp : MemLp g 2 (μ : Measure Configuration),
        transition X.laws t g =ᵐ[(μ : Measure Configuration)]
          (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ))
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (hYAction : ∀ t, Y.apply t = formSemigroup μ t) :
    QuasiEverywhere μ (fun θ => ∀ pq : ℚ × ℚ,
      versionMarginal X.laws (rationalTime pq.2 - rationalTime pq.1) θ =
        versionMarginal (tailPathKernelIntoReceiving Y) (rationalTime pq.2 - rationalTime pq.1) θ) := by
  let : IsMarkovKernel X.laws := X.markov
  obtain ⟨g, hC, h01, hDet⟩ := exists_countable_continuous_measureDetermining
  have hB (n : ℕ) : Bornology.IsBounded (range (g n)) :=
    isCompact_Icc.isBounded.subset (range_subset_iff.mpr (h01 n))
  have hLp (n : ℕ) : MemLp (g n) 2 (μ : Measure Configuration) :=
    MemLp.of_bound (hC n).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (h01 n θ).1] using (h01 n θ).2)
  apply QuasiEverywhere.forall_countable hcl
  intro pq
  let t := rationalTime pq.2 - rationalTime pq.1
  refine (QuasiEverywhere.forall_countable hcl (fun n => tail_transition_eq_quasiEverywhere
    hcl X hXAction Y hYAction t (hC n).measurable (hLp n) (hB n))).mono ?_
  intro θ hθ
  apply stateMeasure_eq_of_comap_inl_eq
  apply hDet
  intro n
  rw [integral_versionMarginal_comap X.laws t θ (hC n).measurable,
    integral_versionMarginal_comap (tailPathKernelIntoReceiving Y) t θ (hC n).measurable]
  exact hθ n

private theorem tail_ae_rational_alive {μ : Law} (Y : SineBetaTailTriviality.PaperDiffusion μ)
    (θ : Configuration) :
    ∀ᵐ ω ∂tailPathKernelIntoReceiving Y θ, ∀ q : ℚ, rationalPathCoordinates ω q ≠ cemetery := by
  apply ae_all_iff.mpr
  intro q
  rw [tailPathKernelIntoReceiving_apply]
  apply (ae_map_iff measurable_tailPathToCanonical.aemeasurable ?_).mpr
  · exact ae_of_all _ (fun w => by rw [rationalPathCoordinates, tailPathToCanonical_at]; exact Sum.inl_ne_inr)
  · exact (measurable_pathEval (rationalTime q)) measurableSet_liveState

                                                                            
                                                                          
                                                                         
theorem quasiEverywhere_pathLaw_eq_tail_of_semigroup {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ)
    (hXAction : ∀ (t : Time) (g : Configuration → ℝ), Measurable g →
      ∀ hgLp : MemLp g 2 (μ : Measure Configuration),
        transition X.laws t g =ᵐ[(μ : Measure Configuration)]
          (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ))
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (hYAction : ∀ t, Y.apply t = formSemigroup μ t) :
    QuasiEverywhere μ (fun θ => X.laws θ = tailPathKernelIntoReceiving Y θ) := by
  let bad := {θ : Configuration | ¬ ∀ pq : ℚ × ℚ,
    versionMarginal X.laws (rationalTime pq.2 - rationalTime pq.1) θ =
      versionMarginal (tailPathKernelIntoReceiving Y) (rationalTime pq.2 - rationalTime pq.1) θ}
  have hBad : capacity μ bad = 0 := tail_rationalGapMarginal_eq_quasiEverywhere hcl X hXAction Y hYAction
  obtain ⟨F, hF, hSub⟩ := (formExceptional_iff_capacity_eq_zero hcl bad).mpr hBad
  let N := (⋃ n, F n)ᶜ
  have hN : MeasurableSet N := (MeasurableSet.iUnion fun n => (hF.2.1 n).measurableSet).compl
  have hNc : capacity μ N = 0 := hF.capacity_compl_iUnion_eq_zero
  have hEq : ∀ θ ∉ N, ∀ p q : ℚ,
      versionMarginal X.laws (rationalTime q - rationalTime p) θ =
        versionMarginal (tailPathKernelIntoReceiving Y) (rationalTime q - rationalTime p) θ := by
    intro θ hθ p q
    by_contra hn
    exact hθ (hSub (show θ ∈ bad from fun h => hn (h (p, q))))
  have hOutside : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    simpa [QuasiEverywhere] using hNc
  have hAvoid := X.quasiEverywhere_ae_rational_pathEval_not_mem_capacity_null hcl hN hNc
  have hAlive := X.quasiEverywhere_ae_path_forall_ne_cemetery hcl
  refine (QuasiEverywhere.and hcl hOutside (QuasiEverywhere.and hcl (tail_outside_exceptional hcl Y)
    (QuasiEverywhere.and hcl X.strongMarkov (QuasiEverywhere.and hcl hAlive hAvoid)))).mono ?_
  rintro θ ⟨hθ, hYθ, hMX, hAliveX, hAvoidX⟩
  let : IsMarkovKernel X.laws := X.markov
  have hDetX : VersionDeterministicMarkovAt X.laws θ :=
    fun t s _ hA _ hg hgb => integral_future_at_deterministic_time hMX t s hA hg hgb
  have hRatX : ∀ᵐ ω ∂X.laws θ, ∀ q : ℚ, rationalPathCoordinates ω q ≠ cemetery :=
    hAliveX.mono fun _ hw q => hw (rationalTime q)
  have hRatY := tail_ae_rational_alive Y θ
  exact pathLaw_eq_of_rationalLivingCylinders hRatX hRatY
    (version_rationalLivingCylinders_eq X.laws (tailPathKernelIntoReceiving Y) θ N hEq hθ
      hDetX (tailPathKernelIntoReceiving_deterministicMarkov Y θ hYθ) hRatX hRatY hAvoidX)

end

end CollisionNoncollision

end
