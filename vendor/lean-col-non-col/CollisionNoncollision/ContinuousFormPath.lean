module

public import CollisionNoncollision.CanonicalRationalMarkov
public import CollisionNoncollision.RationalPathRealizesForm
public import CollisionNoncollision.RationalSkeletonContinuity

/-! The reconstructed canonical form paths have the exact original
transition semigroup, symmetry, properness and rational restart. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

theorem canonicalRationalPathKernel_hasRationalFormMarginals
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    (hPath : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, CanonicalRationalPathGood F ω)) :
    HasRationalFormMarginals hcl (canonicalRationalPathKernel hF (rationalMarkovKernel K hCK)) := by
  let L := rationalMarkovKernel K hCK
  have hQN : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    simpa only [QuasiEverywhere, not_not, ofPred_mem_eq] using hNcap
  refine (QuasiEverywhere.and hcl hQN hPath).mono fun θ hθ q => ?_
  rw [canonicalRationalPathKernel_coordinate hF L θ hθ.2 q]
  have hMap : ((L θ).map (fun ω => ω q)).map (Sum.inl : Configuration → State) =
      (L θ).map (fun ω => Sum.inl (ω q)) := Measure.map_map measurable_inl (measurable_pi_apply q)
  exact hMap.symm.trans (congrArg (fun ν : Measure Configuration => ν.map Sum.inl)
    ((rationalMarkovKernel_coordinate_law K hCK θ q).trans (hGood θ hθ.1 q)))

theorem canonicalRationalPathKernel_quasiEverywhere_startsAt {μ : Law}
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r) (h0 : K 0 = Kernel.id)
    {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    (hPath : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, CanonicalRationalPathGood F ω)) :
    QuasiEverywhere μ (StartsAt (canonicalRationalPathKernel hF (rationalMarkovKernel K hCK))) :=
  hPath.mono fun θ hθ => canonicalRationalPathKernel_starts hF _ θ hθ
    (rationalMarkovKernel_starts K hCK h0 θ)

theorem exists_continuous_form_path_of_closable {μ : Law} (hcl : Closable μ) :
    ∃ P : PathKernel, IsMarkovKernel P ∧ QuasiEverywhere μ (StartsAt P) ∧
      QuasiEverywhere μ (RationalDeterministicMarkovAt P) ∧
      IsSymmetricLawFamily μ P ∧ RealizesForm μ P ∧
      (∀ (t : Time), 0 < t → ∀ f : Configuration → ℝ,
        Measurable f → MemLp f 2 (μ : Measure Configuration) →
        QuasiContinuous μ (transition P t f)) := by
  obtain ⟨N, K, hN, hCap, hK, h0, hCK, hGood₀⟩ := exists_rational_formTransitionSemigroup hcl
  let : ∀ q, IsMarkovKernel (K q) := hK
  have hGood := fun θ hθ q => (hGood₀ θ hθ q).1
  obtain ⟨F, _hF, hComp, hPath⟩ := exists_rationalSkeleton_good_continuous hcl hN hCap K hCK h0 hGood
  let P := canonicalRationalPathKernel hComp (rationalMarkovKernel K hCK)
  have hMarg := canonicalRationalPathKernel_hasRationalFormMarginals hcl hCap K hCK hGood hComp hPath
  have hAction (t : Time) (f : Configuration → ℝ) (hf : Measurable f)
      (hfLp : MemLp f 2 (μ : Measure Configuration)) :
      transition P t f =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ) :=
    ae_transition_formSemigroup_of_rationalFormMarginals hcl hMarg t hf hfLp
  refine ⟨P, inferInstance, canonicalRationalPathKernel_quasiEverywhere_startsAt K hCK h0 hComp hPath,
    quasiEverywhere_canonicalRationalPathKernel_deterministicMarkov hcl hCap K hCK h0 hGood hComp hPath,
    isSymmetricLawFamily_of_transition_eq_formSemigroup P hAction,
    realizesForm_of_transition_eq_formSemigroup hcl P hAction, ?_⟩
  intro t ht f hf hfLp
  exact quasiContinuous_transition_of_rationalFormMarginals hcl hMarg ht hf hfLp

end

end CollisionNoncollision

end
