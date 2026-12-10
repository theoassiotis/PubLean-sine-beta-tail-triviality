module

public import SineBetaMom.ReversedCanonicalLogFrameDataAdapted
public import SineBetaMom.ReversedCanonicalStochasticResidual
public import SineBetaMom.HyperbolicWeightedStepRightReversal
import SineBetaMom.ReversedCanonicalRawPastEquation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem measurable_reversedCanonicalFiniteVariationError_sample
    {Ω : Type*} [MeasurableSpace Ω] (β z a b : ℝ) (n : ℕ)
    (F : ℝ → Ω → ℝ × ℝ) (f : ℕ → ℕ → Ω → ℝ × ℝ)
    (hF : ∀ t, Measurable (F t)) (hf : ∀ n j, Measurable (f n j)) :
    Measurable (fun ω => reversedCanonicalStochasticFiniteVariationError
      β z a b (fun t => F t ω) (fun n j => f n j ω) n) := by
  let τ := phaseEulerUniformGrid a b n
  change Measurable (fun ω => ∑ j ∈ Finset.range n,
    canonicalPhaseAngleDifferential (F (τ j) ω)
      (f n j ω-((b-a)/(n:ℝ)) • canonicalPhaseReversedDrift β 0 z (τ j) (F (τ j) ω)))
  apply Finset.measurable_fun_sum
  intro j _
  have hD : Measurable (fun q : ℝ × ℝ => canonicalPhaseReversedDrift β 0 z (τ j) q) := by
    unfold canonicalPhaseReversedDrift
    fun_prop
  let G (ω : Ω) := f n j ω -
    ((b-a)/(n:ℝ)) • canonicalPhaseReversedDrift β 0 z (τ j) (F (τ j) ω)
  have hG : Measurable G := (hf n j).sub
    ((measurable_const (a := (b-a)/(n:ℝ))).smul (hD.comp (hF (τ j))))
  have hFG : Measurable (fun ω => (F (τ j) ω,G ω)) := (hF (τ j)).prodMk hG
  change Measurable ((fun q : (ℝ × ℝ) × (ℝ × ℝ) => canonicalPhaseAngleDifferential q.1 q.2) ∘
    (fun ω => (F (τ j) ω,G ω)))
  exact measurable_reversedCanonicalStochastic_differential.comp hFG

/-- The regular source frame's finite-variation estimate holds in
probability on every compact logarithmic-time interval. -/
private theorem tendstoInMeasure_reversedCanonicalUpwardLogFiniteVariation
    {P : PhaseModel} [IsProbabilityMeasure P.law]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : P.Sample → OneSidedRealPath × OneSidedRealPath} (hp : Measurable p)
    (hGood : ∀ᵐ ω ∂P.law,
      ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint (p ω))
        (hyperbolicDecayRate β δ) (1/8))
    (z : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    TendstoInMeasure P.law (fun n ω => reversedCanonicalStochasticFiniteVariationError
      β z a b (fun t => reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t (p ω))
      (fun n j => reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j (p ω))
      n) atTop (fun _ => 0) := by
  let F (t : ℝ) := reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t ∘ p
  let f (n j : ℕ) := reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j ∘ p
  have hFM (t : ℝ) : Measurable (F t) :=
    (measurable_reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t).comp hp
  have hfM (n j : ℕ) : Measurable (f n j) :=
    (measurable_reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j).comp hp
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact (measurable_reversedCanonicalFiniteVariationError_sample β z a b n F f hFM hfM).aestronglyMeasurable
  · filter_upwards [hGood] with ω hω
    simpa only [reversedCanonicalStochasticFiniteVariationError, phaseEulerUniformGrid_step] using
      (reversedCanonicalUpwardLogFiniteVariation_regular hβ hδ hX endpoint hω z hab hb).2

/-- The literal jointly continuous canonical phase of the upward source
has the logarithmic-time phase equation on compact intervals through zero. -/
theorem tendstoInMeasure_reversedCanonicalUpwardLogPhase_residual
    {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath) (hX : Measurable X)
    (h₀ : ∀ᵐ p ∂μ.prod μ, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod μ)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b-X p a))
    (P : PhaseModel) (hProb : IsProbabilityMeasure P.law) (hNoise : IsBrownianNoise P)
    (p : P.Sample → OneSidedRealPath × OneSidedRealPath) (hp : MeasurePreserving p P.law (μ.prod μ))
    (hD : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω =
      reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t)) :
    let Φ (z t : ℝ) (ω : P.Sample) := reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) (p ω) (z,t)
    ∀ z a b, a ≤ b → b ≤ 0 → TendstoInMeasure P.law
      (fun n ω => Φ z b ω - Φ z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω) atTop (fun _ => 0) := by
  intro Φ z a b hab hb
  let : IsProbabilityMeasure P.law := hProb
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ := fun _ => 0
  let τ := phaseEulerUniformGrid a b
  let F (t : ℝ) := reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t ∘ p
  let f (n j : ℕ) := reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j ∘ p
  obtain ⟨φ, hAdapt, hSource⟩ :=
    exists_modelAdapted_reversedCanonicalUpwardLogPhase hB hβ hδ hX h₀ hLeft endpoint hNoise hp hD
  obtain ⟨J, hJ, hJE⟩ := exists_hyperbolicNormalizedLeftLimit_agree_reversedPositive
    hNoise (δ+1/2) hp hD hX hLeft
  have hSub : Icc a b ⊆ Iic 0 := fun _ ht => ht.2.trans hb
  have hFM (t : ℝ) : AEMeasurable (F t) P.law :=
    ((measurable_reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t).comp hp.measurable).aemeasurable
  have hfM (n j : ℕ) : AEMeasurable (f n j) P.law :=
    ((measurable_reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j).comp
      hp.measurable).aemeasurable
  have hReg : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc a b) ∧
      ContinuousOn (fun t => φ z t ω) (Icc a b) ∧
      (∀ t ∈ Icc a b, F t ω ≠ 0) ∧
      (∀ t ∈ Icc a b, ∃ k : ℤ, φ z t ω =
        canonicalPhasePrincipalAngle (F t ω)+4*Real.pi*(k : ℝ)) := by
    filter_upwards [hSource] with ω hω
    have hF := reversedCanonicalUpwardLogFrame_regular hβ hδ hX endpoint hω.1 z
    have hΦ : Continuous (fun t => Φ z t ω) :=
      (reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω)).continuous.comp
        (continuous_const.prodMk continuous_id)
    refine ⟨hF.1.mono hSub, hΦ.continuousOn.congr (fun t ht => hω.2 z t (hSub ht)),
      fun t ht => (hF.2 t (hSub ht)).1, ?_⟩
    intro t ht
    obtain ⟨k,hk⟩ := (hF.2 t (hSub ht)).2
    exact ⟨k,(hω.2 z t (hSub ht)).trans hk⟩
  have hfB : ∀ᵐ ω ∂P.law, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n →
      ‖f n j ω‖ ≤ C*((b-a)/(n:ℝ)) := by
    filter_upwards [hSource] with ω hω
    simpa only [f, Function.comp_apply, phaseEulerUniformGrid_step] using
      (reversedCanonicalUpwardLogFiniteVariation_regular hβ hδ hX endpoint hω.1 z hab hb).1
  have hStep : ∀ᵐ ω ∂P.law, ∀ n j, j < n →
      F (τ n (j+1)) ω =
        ((F (τ n j) ω).1-J (τ n j) (τ n (j+1)) ω*(F (τ n j) ω).2,
          Real.exp ((noiseIncrement P (τ n j) (τ n (j+1)) ω).2-(δ+1/2)*((b-a)/(n:ℝ)))*
            (F (τ n j) ω).2) + f n j ω := by
    filter_upwards [hD] with ω hd n j hj
    let s := τ n j
    let t := τ n (j+1)
    have hs : s ≤ 0 := hSub (phaseEulerUniformGrid_mem_Icc hab (Nat.zero_lt_of_lt hj) hj.le)
    have ht : t ≤ 0 := hSub (phaseEulerUniformGrid_mem_Icc hab (Nat.zero_lt_of_lt hj) (Nat.succ_le_of_lt hj))
    have hdt : t-s = (b-a)/(n:ℝ) := phaseEulerUniformGrid_step a b n j
    have hYinc : (reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t)).2 -
        (reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) s)).2 =
        (noiseIncrement P s t ω).2 := by
      rw [← hd t ht, ← hd s hs]
      rfl
    have hJω : J s t ω = reversedCanonicalUpwardLogJ X δ s t (p ω) :=
      congrFun (hJE s t ht) ω
    have h := reversedCanonicalUpwardLogFrame_eq_step hβ hδ hX endpoint z s t (p ω)
    dsimp only at h
    rw [hYinc, hdt, ← hJω] at h
    exact h
  have hFV := tendstoInMeasure_reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint hp.measurable
    (hSource.mono fun _ h => h.1) z hab hb
  have hR := tendstoInMeasure_reversedCanonicalStochasticPhaseResidual hNoise β δ z hab
    F (φ z) f hFM (hAdapt z) hfM hJ hReg hfB hStep hFV
  have hEq : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, φ z t ω = Φ z t ω :=
    hSource.mono fun ω hω t ht => hω.2 z t (hSub ht)
  exact tendstoInMeasure_phaseResidual_of_ae_eq (P := phaseWithSameNoise P Φ) (Φ := φ)
    (z := z) hab hEq hR

end SineBetaMom

end
