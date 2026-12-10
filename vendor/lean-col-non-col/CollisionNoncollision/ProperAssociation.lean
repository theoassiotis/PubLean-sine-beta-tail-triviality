module

public import CollisionNoncollision.ContinuousFormPath
public import CollisionNoncollision.CanonicalPathTransitionContinuity
public import CollisionNoncollision.StrongMarkovApproximationUpgrade

/-! Proper association on the original canonical configuration path space. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set

noncomputable section

                                                                       
                                                                           
                                         
theorem exists_properlyAssociatedDiffusion_of_closable {μ : Law} (hcl : Closable μ) :
    Nonempty (ProperlyAssociatedDiffusion μ) := by
  obtain ⟨N, K, hN, hCap, hK, h0, hCK, hGood₀⟩ := exists_rational_formTransitionSemigroup hcl
  let : ∀ q, IsMarkovKernel (K q) := hK
  have hGood := fun θ hθ q => (hGood₀ θ hθ q).1
  obtain ⟨F, _hF, hComp, hPath⟩ := exists_rationalSkeleton_good_continuous hcl hN hCap K hCK h0 hGood
  let P := canonicalRationalPathKernel hComp (rationalMarkovKernel K hCK)
  have hMarg := canonicalRationalPathKernel_hasRationalFormMarginals hcl hCap K hCK hGood hComp hPath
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
      transition P t g =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t (hgLp.toLp g) : Configuration → ℝ) :=
    ae_transition_formSemigroup_of_rationalFormMarginals hcl hMarg t hg hgLp
  exact ⟨{
    laws := P
    markov := inferInstance
    starts := canonicalRationalPathKernel_quasiEverywhere_startsAt K hCK h0 hComp hPath
    strongMarkov := hStrong
    symmetric := isSymmetricLawFamily_of_transition_eq_formSemigroup P hAction
    realizesForm := realizesForm_of_transition_eq_formSemigroup hcl P hAction
    proper := fun _ ht _ hg hgLp =>
      quasiContinuous_transition_of_rationalFormMarginals hcl hMarg ht hg hgLp }⟩

end

end CollisionNoncollision

end
