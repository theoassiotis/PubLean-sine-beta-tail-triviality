module

public import CollisionNoncollision.ProperAssociation
public import CollisionNoncollision.AllTimeExceptionalAvoidance
public import CollisionNoncollision.AssociatedPathUniqueness
public import CollisionNoncollision.QuasiContinuousAlgebra
public import SineBetaTailTriviality.Companion.TailSemigroupBridge
public import SineBetaTailTriviality.Companion.TailQuasiContinuityBridge
public import SineBetaTailTriviality.CollisionConsequences
public import SineBetaTailTriviality.Companion.CanonicalPathMap
public import SineBetaTailTriviality.Companion.CanonicalStoppingTime
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conservative canonical process, expressed on the tail project's continuous
configuration paths. The analytic statements retain the selected path laws, rather
than choosing new versions of individual transition functions. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

local instance canonicalToTailPathTopology :
    TopologicalSpace SineBetaTailTriviality.ConfigurationPath :=
  inferInstanceAs (TopologicalSpace C(ℝ≥0, Configuration))

local instance canonicalToTailPathBorel :
    BorelSpace SineBetaTailTriviality.ConfigurationPath := ⟨rfl⟩

/-- The checked canonical construction also supplies its actual all-time action
on the closed-form semigroup. -/
theorem exists_properlyAssociatedDiffusion_with_formSemigroup_action
    {μ : Law} (hcl : Closable μ) :
    ∃ X : ProperlyAssociatedDiffusion μ,
      ∀ (t : Time) (g : Configuration → ℝ) (_hg : Measurable g)
        (hgLp : MemLp g 2 (μ : Measure Configuration)),
        transition X.laws t g =ᵐ[(μ : Measure Configuration)]
          (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ) := by
  obtain ⟨N, K, hN, hCap, hK, h0, hCK, hGood₀⟩ := exists_rational_formTransitionSemigroup hcl
  let : ∀ q, IsMarkovKernel (K q) := hK
  have hGood := fun θ hθ q => (hGood₀ θ hθ q).1
  obtain ⟨F, _hF, hComp, hPath⟩ :=
    exists_rationalSkeleton_good_continuous hcl hN hCap K hCK h0 hGood
  let P := canonicalRationalPathKernel hComp (rationalMarkovKernel K hCK)
  have hMarg := canonicalRationalPathKernel_hasRationalFormMarginals
    hcl hCap K hCK hGood hComp hPath
  have hDet := quasiEverywhere_canonicalRationalPathKernel_deterministicMarkov
    hcl hCap K hCK h0 hGood hComp hPath
  obtain ⟨f, hf, hf01, hDetermine⟩ := exists_countable_continuous_measureDetermining
  have hCont := quasiEverywhere_canonicalRationalPath_transition_responses_continuous
    hcl hN hCap K hCK h0 hGood hComp hPath hMarg f hf hf01
  have hStrong : QuasiEverywhere μ (StrongMarkovAt P) :=
    (QuasiEverywhere.and hcl hDet hCont).mono fun _ h =>
      strongMarkovAt_of_rational_deterministicMarkov P f hf hf01 hDetermine h.1 h.2
  have hAction (t : Time) (g : Configuration → ℝ) (hg : Measurable g)
      (hgLp : MemLp g 2 (μ : Measure Configuration)) :
      transition P t g =ᵐ[(μ : Measure Configuration)]
        (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ) :=
    ae_transition_formSemigroup_of_rationalFormMarginals hcl hMarg t hg hgLp
  exact ⟨{
    laws := P
    markov := inferInstance
    starts := canonicalRationalPathKernel_quasiEverywhere_startsAt K hCK h0 hComp hPath
    strongMarkov := hStrong
    symmetric := isSymmetricLawFamily_of_transition_eq_formSemigroup P hAction
    realizesForm := realizesForm_of_transition_eq_formSemigroup hcl P hAction
    proper := fun _ ht _ hg hgLp =>
      quasiContinuous_transition_of_rationalFormMarginals hcl hMarg ht hg hgLp }, hAction⟩

                                                                                
                                                                                 
theorem ProperlyAssociatedDiffusion.ae_transition_eq_formSemigroup
    {μ : Law} (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ)
    (t : Time) (g : Configuration → ℝ) (hg : Measurable g)
    (hgLp : MemLp g 2 (μ : Measure Configuration)) :
    transition X.laws t g =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ) := by
  obtain ⟨Y, hY⟩ := exists_properlyAssociatedDiffusion_with_formSemigroup_action hcl
  have hXY := ae_of_quasiEverywhere
    (quasiEverywhere_pathLaw_eq_of_same_form hcl X Y)
  filter_upwards [hXY, hY t g hg hgLp] with θ hθ hAct
  simpa only [transition, hθ] using hAct

                                                                              
                                                                     
def canonicalTailLaw {μ : Law} (X : ProperlyAssociatedDiffusion μ) :
    Kernel Configuration SineBetaTailTriviality.ConfigurationPath :=
  X.laws.map canonicalPathToTail

theorem canonicalTailLaw_markov {μ : Law} (X : ProperlyAssociatedDiffusion μ) :
    IsMarkovKernel (canonicalTailLaw X) := by
  let : IsMarkovKernel X.laws := X.markov
  exact Kernel.IsMarkovKernel.map X.laws measurable_canonicalPathToTail

theorem canonicalTailLaw_map_back {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) :
    (canonicalTailLaw X θ).map tailPathToCanonical = X.laws θ := by
  rw [canonicalTailLaw, Kernel.map_apply _ measurable_canonicalPathToTail,
    Measure.map_map measurable_tailPathToCanonical measurable_canonicalPathToTail]
  calc
    _ = (X.laws θ).map id := Measure.map_congr <|
      hAlive.mono fun ω hω => tailPathToCanonical_canonicalPathToTail ω hω
    _ = _ := Measure.map_id

theorem canonicalTailLaw_starts {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) (hStart : StartsAt X.laws θ)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) :
    ∀ᵐ w ∂canonicalTailLaw X θ, w.at 0 = θ := by
  have hStart' : ∀ᵐ ω ∂X.laws θ, ω.val 0 = Sum.inl θ := hStart
  rw [← canonicalTailLaw_map_back X θ hAlive] at hStart'
  have h := ae_of_ae_map measurable_tailPathToCanonical.aemeasurable hStart'
  exact h.mono fun w hw => Sum.inl.inj hw

theorem canonicalTailLaw_stays {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) (N : Set Configuration)
    (hAvoid : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' N)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) :
    ∀ᵐ w ∂canonicalTailLaw X θ, ∀ t, w.at t ∉ N := by
  have h := ae_of_ae_map measurable_tailPathToCanonical.aemeasurable
    (canonicalTailLaw_map_back X θ hAlive ▸ hAvoid)
  exact h.mono fun w hw t ht => hw t ⟨w.at t, ht, rfl⟩

theorem canonicalTailLaw_transition_eq {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery)
    (t : Time) (g : Configuration → ℝ) (hg : Measurable g) :
    (∫ w, g (w.at t) ∂canonicalTailLaw X θ) = transition X.laws t g θ := by
  rw [canonicalTailLaw, Kernel.map_apply _ measurable_canonicalPathToTail]
  have hMap : (∫ w, g (w.at t) ∂(X.laws θ).map canonicalPathToTail) =
      ∫ ω, g ((canonicalPathToTail ω).at t) ∂X.laws θ := by
    simpa only [Function.comp_def] using integral_map
      measurable_canonicalPathToTail.aemeasurable
      (hg.comp (SineBetaTailTriviality.measurable_configurationPath_at t)).aestronglyMeasurable
  rw [hMap]
  change (∫ ω, g ((canonicalPathToTail ω).at t) ∂X.laws θ) =
    ∫ ω, onState g (ω.val t) ∂X.laws θ
  apply integral_congr_ae
  filter_upwards [hAlive] with ω hω
  rw [← inl_canonicalPathToTail_at ω hω t]
  rfl

theorem canonicalTailLaw_quasiEverywhere_transition_eq {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (g : Configuration → ℝ)
    (hg : Measurable g) :
    QuasiEverywhere μ (fun θ =>
      (∫ w, g (w.at t) ∂canonicalTailLaw X θ) = transition X.laws t g θ) :=
  (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl).mono fun θ hθ =>
    canonicalTailLaw_transition_eq X θ hθ t g hg

theorem canonicalTailLaw_representsSemigroup {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (g : Configuration → ℝ)
    (hgLp : MemLp g 2 (μ : Measure Configuration)) (hg : Measurable g) :
    (fun θ => ∫ w, g (w.at t) ∂canonicalTailLaw X θ) =ᵐ[(μ : Measure Configuration)]
      (receivingPaperSemigroup μ hcl).apply t (hgLp.toLp g) := by
  change (fun θ => ∫ w, g (w.at t) ∂canonicalTailLaw X θ) =ᵐ[(μ : Measure Configuration)]
    (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ)
  filter_upwards [ae_of_quasiEverywhere
    (canonicalTailLaw_quasiEverywhere_transition_eq hcl X t g hg),
    X.ae_transition_eq_formSemigroup hcl t g hg hgLp] with θ h₁ h₂
  exact h₁.trans h₂

theorem canonicalTailLaw_quasiContinuousTransition {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t)
    (g : Configuration → ℝ) (hg : Measurable g)
    (hb : Bornology.IsBounded (range g)) :
    SineBetaTailTriviality.QuasiContinuous μ
      (fun θ => ∫ w, g (w.at t) ∂canonicalTailLaw X θ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hgLp : MemLp g 2 (μ : Measure Configuration) :=
    MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun θ => hC _ ⟨θ, rfl⟩)
  apply tail_quasiContinuous_of_receiving hcl
  exact (X.proper t ht g hg hgLp).congr_quasiEverywhere hcl
    ((canonicalTailLaw_quasiEverywhere_transition_eq hcl X t g hg).mono fun _ h => h.symm)

/-- Equality against stopping-time events implies equality against every bounded
real stopping-time observable. This measure-theoretic step is independent of the
choice of path-space extension. -/
theorem integral_mul_eq_of_preimage_setIntegral_eq
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {f g H : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hH : Measurable H) (hb : Bornology.IsBounded (range H))
    (hSet : ∀ B : Set ℝ, MeasurableSet B →
      (∫ ω in H ⁻¹' B, f ω ∂ν) = ∫ ω in H ⁻¹' B, g ω ∂ν) :
    (∫ ω, H ω * f ω ∂ν) = ∫ ω, H ω * g ω ∂ν := by
  let m₀ : MeasurableSpace Ω := inferInstance
  let m : MeasurableSpace Ω := MeasurableSpace.comap H inferInstance
  let : MeasurableSpace Ω := m₀
  have hm : m ≤ m₀ := hH.comap_le
  have hHm : @Measurable Ω ℝ m inferInstance H := measurable_iff_comap_le.mpr le_rfl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hBound : ∀ᵐ ω ∂ν, ‖H ω‖ ≤ C :=
    Eventually.of_forall fun ω => hC _ ⟨ω, rfl⟩
  have hfH := hf.bdd_mul hH.aestronglyMeasurable hBound
  have hgH := hg.bdd_mul hH.aestronglyMeasurable hBound
  have hcond : ν[f | m] =ᵐ[ν] ν[g | m] := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun _ _ _ => integrable_condExp.integrableOn)
      (fun _ _ _ => integrable_condExp.integrableOn)
      _ stronglyMeasurable_condExp.aestronglyMeasurable
        stronglyMeasurable_condExp.aestronglyMeasurable
    intro A hA _
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    rw [setIntegral_condExp hm hf hA, setIntegral_condExp hm hg hA]
    exact hSet B hB
  calc
    _ = ∫ ω, ν[H * f | m] ω ∂ν := (integral_condExp hm).symm
    _ = ∫ ω, H ω * ν[f | m] ω ∂ν := integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_left hHm.stronglyMeasurable.aestronglyMeasurable hfH hf)
    _ = ∫ ω, H ω * ν[g | m] ω ∂ν := integral_congr_ae
      (hcond.mono fun ω hω => congrArg (H ω * ·) hω)
    _ = ∫ ω, ν[H * g | m] ω ∂ν := (integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_left hHm.stronglyMeasurable.aestronglyMeasurable hgH hg)).symm
    _ = _ := integral_condExp hm

theorem tail_pastSigma_le (t : Time) :
    SineBetaTailTriviality.pastSigma t ≤
      (inferInstance : MeasurableSpace SineBetaTailTriviality.ConfigurationPath) := by
  apply iSup_le
  intro s
  exact (SineBetaTailTriviality.measurable_configurationPath_at s.val).comap_le

theorem measurable_tail_boundedStoppingTime
    {σ : SineBetaTailTriviality.ConfigurationPath → Time}
    (hσ : SineBetaTailTriviality.IsBoundedStoppingTime σ) : Measurable σ := by
  apply measurable_of_Iic
  intro t
  exact tail_pastSigma_le t _ (hσ.2 t)

theorem measurable_tail_atStoppingTime
    {σ : SineBetaTailTriviality.ConfigurationPath → Time}
    (hσ : SineBetaTailTriviality.IsBoundedStoppingTime σ)
    {H : SineBetaTailTriviality.ConfigurationPath → ℝ}
    (hH : SineBetaTailTriviality.IsMeasurableAtStoppingTime σ H) : Measurable H := by
  obtain ⟨M, hM⟩ := hσ.1
  intro B hB
  have h := hH M B hB
  have he : {w | σ w ≤ M} ∩ H ⁻¹' B = H ⁻¹' B := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, hM w, true_and]
  rw [he] at h
  exact tail_pastSigma_le M _ h

/-- A finite stopping-time strong Markov identity weighted by a bounded
observable. It suffices that its level events have extensions agreeing almost
surely with events before the canonical stopping time. -/
theorem StrongMarkovAt.integral_weighted_finite
    (P : PathKernel) [IsMarkovKernel P] (θ : Configuration)
    (hStrong : StrongMarkovAt P θ) (τ : Path → Time)
    (hτ : IsPathStoppingTime (fun ω => (τ ω : WithTop Time)))
    (s : Time) (g : Configuration → ℝ) (hg : Measurable g)
    (hgb : Bornology.IsBounded (range g))
    (H : Path → ℝ) (hH : Measurable H) (hHb : Bornology.IsBounded (range H))
    (hPast : ∀ U : Set ℝ, MeasurableSet U → ∃ A : Set Path,
      IsBeforeStoppingTime (fun ω => (τ ω : WithTop Time)) A ∧
        ∀ᵐ ω ∂P θ, (ω ∈ A ↔ H ω ∈ U)) :
    (∫ ω, H ω * onState g (ω.val (τ ω + s)) ∂P θ) =
      ∫ ω, H ω * onState (transition P s g) (ω.val (τ ω)) ∂P θ := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hgb
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hgC (γ : Configuration) : ‖g γ‖ ≤ C :=
    (hC₀ _ (mem_range_self γ)).trans (le_max_left _ _)
  have hm₁ : Measurable (fun ω : Path => onState g (ω.val (τ ω + s))) := by
    simpa only [WithTop.untopD_coe, onState, Function.comp_def] using
      (hg.sumElim measurable_const).comp (measurable_stopped_pathEval hτ s)
  have hm₂ : Measurable (fun ω : Path => onState (transition P s g) (ω.val (τ ω))) := by
    simpa only [WithTop.untopD_coe, add_zero, onState, Function.comp_def] using
      ((measurable_transition_of_markovKernel P s hg).sumElim measurable_const).comp
        (measurable_stopped_pathEval hτ 0)
  apply integral_mul_eq_of_preimage_setIntegral_eq (P θ)
    (Integrable.of_bound hm₁.aestronglyMeasurable C
      (Eventually.of_forall fun ω => norm_onState_le_of_bound hC hgC _))
    (Integrable.of_bound hm₂.aestronglyMeasurable C
      (Eventually.of_forall fun ω => norm_onState_le_of_bound hC
        (norm_transition_le_of_bound P s hg hC hgC) _)) hH hHb
  intro U hU
  obtain ⟨A, hA, hEq⟩ := hPast U hU
  have hRestrict : (P θ).restrict A = (P θ).restrict (H ⁻¹' U) :=
    Measure.restrict_congr_set (hEq.mono fun _ h => propext h)
  have h := hStrong (fun ω => (τ ω : WithTop Time)) A hτ hA s g hg hgb
  simpa only [WithTop.untopD_coe, WithTop.coe_lt_top, ofPred_true,
    inter_univ, hRestrict] using h

theorem integral_canonicalTailLaw {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) (F : SineBetaTailTriviality.ConfigurationPath → ℝ)
    (hF : Measurable F) :
    (∫ w, F w ∂canonicalTailLaw X θ) =
      ∫ ω, F (canonicalPathToTail ω) ∂X.laws θ := by
  rw [canonicalTailLaw, Kernel.map_apply _ measurable_canonicalPathToTail]
  exact integral_map measurable_canonicalPathToTail.aemeasurable hF.aestronglyMeasurable

theorem canonicalTailLaw_strongMarkov {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (N : Set Configuration)
    (hGood : ∀ θ ∉ N, StartsAt X.laws θ ∧ StrongMarkovAt X.laws θ ∧
      (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) ∧
      (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' N))
    (θ : Configuration) (hθ : θ ∉ N)
    (σ : SineBetaTailTriviality.ConfigurationPath → Time)
    (hσ : SineBetaTailTriviality.IsBoundedStoppingTime σ)
    (t : Time) (H : SineBetaTailTriviality.ConfigurationPath → ℝ)
    (g : Configuration → ℝ)
    (hH : SineBetaTailTriviality.IsMeasurableAtStoppingTime σ H)
    (hHb : Bornology.IsBounded (range H)) (hg : Measurable g)
    (hgb : Bornology.IsBounded (range g)) :
    (∫ w, H w * g (w.at (σ w + t)) ∂canonicalTailLaw X θ) =
      ∫ w, H w * (∫ v, g (v.at t) ∂canonicalTailLaw X (w.at (σ w)))
        ∂canonicalTailLaw X θ := by
  let : IsMarkovKernel X.laws := X.markov
  have hAlive := (hGood θ hθ).2.2.1
  have hAvoid := (hGood θ hθ).2.2.2
  have hHm := measurable_tail_atStoppingTime hσ hH
  obtain ⟨τ, hτ, hτEq, hExt⟩ := exists_canonicalStoppingTime_extension hσ
  have hPast (U : Set ℝ) (hU : MeasurableSet U) : ∃ A : Set Path,
      IsBeforeStoppingTime (fun ω => (τ ω : WithTop Time)) A ∧
        ∀ᵐ ω ∂X.laws θ, (ω ∈ A ↔ H (canonicalPathToTail ω) ∈ U) := by
    obtain ⟨A, hA, hAEq⟩ := hExt (H ⁻¹' U) (fun s => hH s U hU)
    exact ⟨A, hA, hAlive.mono fun ω hω => hAEq ω hω⟩
  have hWeighted := StrongMarkovAt.integral_weighted_finite X.laws θ
    (hGood θ hθ).2.1 τ hτ t g hg hgb (H ∘ canonicalPathToTail)
    (hHm.comp measurable_canonicalPathToTail)
    (hHb.subset (by rintro _ ⟨ω, rfl⟩; exact mem_range_self _)) hPast
  have hJoint : Measurable
      (fun p : SineBetaTailTriviality.ConfigurationPath × Time => p.1.at p.2) := by
    change Measurable (fun p : C(Time, Configuration) × Time => p.1 p.2)
    exact continuous_eval.measurable
  have hEval (s : Time) : Measurable
      (fun w : SineBetaTailTriviality.ConfigurationPath => w.at (σ w + s)) :=
    hJoint.comp (measurable_id.prodMk ((measurable_tail_boundedStoppingTime hσ).add_const s))
  have hResponse : Measurable (fun γ : Configuration =>
      ∫ v, g (v.at t) ∂canonicalTailLaw X γ) :=
    (hg.comp (SineBetaTailTriviality.measurable_configurationPath_at t)).stronglyMeasurable.integral_kernel.measurable
  calc
    _ = ∫ ω, (H ∘ canonicalPathToTail) ω * onState g (ω.val (τ ω + t)) ∂X.laws θ := by
      rw [integral_canonicalTailLaw X θ (fun w => H w * g (w.at (σ w + t)))
        (by simpa only [Function.comp_def] using
          measurable_mul.comp (hHm.prodMk (hg.comp (hEval t))))]
      apply integral_congr_ae
      filter_upwards [hAlive] with ω hω
      rw [hτEq ω hω, ← inl_canonicalPathToTail_at ω hω (σ (canonicalPathToTail ω) + t)]
      rfl
    _ = ∫ ω, (H ∘ canonicalPathToTail) ω *
        onState (transition X.laws t g) (ω.val (τ ω)) ∂X.laws θ := hWeighted
    _ = _ := by
      rw [integral_canonicalTailLaw X θ (fun w => H w *
          (∫ v, g (v.at t) ∂canonicalTailLaw X (w.at (σ w))))
        (by simpa only [Function.comp_def] using
          measurable_mul.comp (hHm.prodMk
            (hResponse.comp (by simpa only [add_zero] using hEval 0))))]
      apply integral_congr_ae
      filter_upwards [hAlive, hAvoid] with ω hω hωN
      have hNotN : (canonicalPathToTail ω).at (σ (canonicalPathToTail ω)) ∉ N := by
        intro hN
        exact hωN (σ (canonicalPathToTail ω))
          ⟨_, hN, inl_canonicalPathToTail_at ω hω _⟩
      rw [hτEq ω hω, ← inl_canonicalPathToTail_at ω hω (σ (canonicalPathToTail ω))]
      change H (canonicalPathToTail ω) * transition X.laws t g
        ((canonicalPathToTail ω).at (σ (canonicalPathToTail ω))) = _
      rw [canonicalTailLaw_transition_eq X _ (hGood _ hNotN).2.2.1 t g hg]

                                                                       
                                                                           
theorem exists_canonicalTailDiffusion {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) :
    ∃ Y : SineBetaTailTriviality.PaperDiffusion μ,
      Y.toPaperSemigroup = receivingPaperSemigroup μ hcl ∧ Y.law = canonicalTailLaw X := by
  obtain ⟨N, hN, hCap, hGood⟩ := exists_measurable_allTime_good_exceptional_set hcl X
  refine ⟨{
    toPaperSemigroup := receivingPaperSemigroup μ hcl
    law := canonicalTailLaw X
    probability := canonicalTailLaw_markov X
    exceptional := N
    exceptional_measurable := hN
    exceptional_capacity := ?_
    starts := fun θ hθ => canonicalTailLaw_starts X θ (hGood θ hθ).1 (hGood θ hθ).2.2.1
    stays := fun θ hθ => canonicalTailLaw_stays X θ N (hGood θ hθ).2.2.2 (hGood θ hθ).2.2.1
    representsSemigroup := fun t g hgLp hg _ => canonicalTailLaw_representsSemigroup hcl X t g hgLp hg
    quasiContinuousTransition := canonicalTailLaw_quasiContinuousTransition hcl X
    strongMarkov := canonicalTailLaw_strongMarkov X N hGood }, rfl, rfl⟩
  rwa [tail_capacity_eq_receiving μ hcl]

/-- Companion closability supplies a tail diffusion without further hypotheses. -/
theorem nonempty_paperDiffusion_of_companion_closable {μ : Law} (hcl : Closable μ) :
    Nonempty (SineBetaTailTriviality.PaperDiffusion μ) := by
  obtain ⟨X⟩ := exists_properlyAssociatedDiffusion_of_closable hcl
  obtain ⟨Y, _, _⟩ := exists_canonicalTailDiffusion hcl X
  exact ⟨Y⟩

theorem quasiEverywhere_canonicalTailLaw_eq {μ : Law} (hcl : Closable μ)
    (X Z : ProperlyAssociatedDiffusion μ) :
    QuasiEverywhere μ (fun θ => canonicalTailLaw X θ = canonicalTailLaw Z θ) :=
  (quasiEverywhere_pathLaw_eq_of_same_form hcl X Z).mono fun θ hθ => by
    simp only [canonicalTailLaw, Kernel.map_apply _ measurable_canonicalPathToTail, hθ]

theorem quasiEverywhere_canonicalTailLaw_map_back {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) :
    QuasiEverywhere μ (fun θ =>
      (canonicalTailLaw X θ).map tailPathToCanonical = X.laws θ) :=
  (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl).mono fun θ hθ =>
    canonicalTailLaw_map_back X θ hθ

/-- The constructed tail diffusion, returned together with agreement of its
canonical path laws outside a set of original form capacity zero. -/
theorem exists_canonicalTailDiffusion_with_pathLaw_agreement {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) :
    ∃ Y : SineBetaTailTriviality.PaperDiffusion μ,
      Y.toPaperSemigroup = receivingPaperSemigroup μ hcl ∧
      Y.law = canonicalTailLaw X ∧
      QuasiEverywhere μ (fun θ => tailPathKernelIntoReceiving Y θ = X.laws θ) := by
  obtain ⟨Y, hY, hLaw⟩ := exists_canonicalTailDiffusion hcl X
  refine ⟨Y, hY, hLaw, (quasiEverywhere_canonicalTailLaw_map_back hcl X).mono ?_⟩
  intro θ hθ
  simpa only [tailPathKernelIntoReceiving,
    Kernel.map_apply _ measurable_tailPathToCanonical, hLaw] using hθ

end

end CollisionNoncollision

end
