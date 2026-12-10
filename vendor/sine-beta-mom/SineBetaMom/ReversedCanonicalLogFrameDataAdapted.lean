module

public import SineBetaMom.ReversedCanonicalLogFrameDataSource
import SineBetaMom.PhasePathObservationPast
import SineBetaMom.PhaseFiniteUniquenessEstimates

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The canonical raw-past phase factors through the actual model's
increment record. This gives adaptation on the original measurable
space and agreement with the geometric lift on one common event. -/
theorem exists_modelAdapted_reversedCanonicalUpwardLogPhase
    {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (h₀ : ∀ᵐ p ∂μ.prod μ, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod μ)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b-X p a))
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {p : P.Sample → OneSidedRealPath × OneSidedRealPath} (hp : MeasurePreserving p P.law (μ.prod μ))
    (hD : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω =
      reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t)) :
    ∃ φ : ℝ → ℝ → P.Sample → ℝ,
      (∀ z t, @Measurable P.Sample ℝ (noisePast P t) _ (φ z t)) ∧
      ∀ᵐ ω ∂P.law,
        ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint (p ω))
          (hyperbolicDecayRate β δ) (1/8) ∧
        ∀ z t, t ≤ 0 → φ z t ω = reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω) (z,t) := by
  obtain ⟨raw, hRaw, hRawEq⟩ :=
    exists_reversedCanonicalRawPastPhase_signedSwap_of_weightedLeftSums hB hB hβ hδ hX h₀ hLeft endpoint
  have hFactor (z t : ℝ) :
      ∃ f : (NoisePastInterval (min t 0) → ℝ × ℝ) → ℝ, Measurable f ∧
        raw z (min t 0) = f ∘ continuousDriverPastRecord (min t 0) :=
    (hRaw z (min t 0) (min_le_right _ _)).exists_eq_measurable_comp
  choose f hf hfEq using hFactor
  let φ (z t : ℝ) := f z t ∘ noisePastRecord P (min t 0)
  refine ⟨φ, ?_, ?_⟩
  · intro z t
    apply Measurable.mono _ (monotone_noisePast P (min_le_left t 0)) le_rfl
    rw [noisePast_eq_comap_record]
    exact (hf z t).comp (comap_measurable (noisePastRecord P (min t 0)))
  obtain ⟨B, _, hBPath⟩ := exists_brownianPathObservation hNoise
  filter_upwards [hp.quasiMeasurePreserving.ae hRawEq, hD, hBPath] with ω ho hd hBω
  refine ⟨ho.1, fun z t ht => ?_⟩
  have hPast : continuousDriverPastRecord (min t 0) (B ω) =
      noisePastRecord P (min t 0) ω := by
    funext u
    simp only [continuousDriverPastRecord, noisePastRecord, noiseIncrement, hBω]
  have hEq : φ z t ω = raw z (min t 0) (B ω) := by
    rw [hfEq z t]
    change f z t (noisePastRecord P (min t 0) ω) =
      f z t (continuousDriverPastRecord (min t 0) (B ω))
    rw [hPast]
  have hBD (r : ℝ) (hr : r ≤ 0) : B ω r =
      reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) r) := (hBω r).trans (hd r hr)
  rw [hEq, min_eq_left ht]
  exact ho.2 (B ω) hBD z t ht

end SineBetaMom

end
