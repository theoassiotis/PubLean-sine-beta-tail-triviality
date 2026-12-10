module

public import SineBetaMom.ReversedCanonicalRawPastSignedSwap

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- On any realization with the literal source Brownian record, there is a
phase version measurable in the model's raw past at every time. On a
single full event it agrees with the jointly continuous logarithmic-time
canonical phase everywhere, with the constant continuation after zero. -/
theorem exists_adapted_reversedCanonicalUpwardLogPhase
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a))
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : Ω → OneSidedRealPath × OneSidedRealPath} {B : Ω → BrownianDriverPath}
    (hp : MeasurePreserving p μ (μB.prod μW))
    (hD : ∀ᵐ ω ∂μ, ∀ t ≤ 0, B ω t = reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t))
    (terminal : Ω → ℝ) :
    ∃ φ : ℝ → ℝ → Ω → ℝ,
      (∀ z t, @Measurable Ω ℝ (noisePast (phaseModelWithDriverPath μ B φ terminal) t) inferInstance (φ z t)) ∧
      ∀ᵐ ω ∂μ,
        ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint (p ω))
          (hyperbolicDecayRate β δ) (1/8) ∧
        (∀ z t, φ z t ω = reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω) (z,t)) ∧
        Continuous (fun v : ℝ × ℝ => φ v.1 v.2 ω) ∧
        (∀ z, Tendsto (fun t => φ z t ω) atBot (𝓝 0)) := by
  obtain ⟨raw, hM, hEq⟩ :=
    exists_reversedCanonicalRawPastPhase_signedSwap_of_weightedLeftSums hB hW hβ hδ hX h0 hLeft endpoint
  let φ (z t : ℝ) (ω : Ω) := raw z (min t 0) (B ω)
  refine ⟨φ, ?_, ?_⟩
  · intro z t
    rw [noisePast_phaseModelWithDriverPath μ B φ terminal t]
    have h := (hM z (min t 0) (min_le_right _ _)).mono (continuousDriverPast_mono (min_le_left _ _)) le_rfl
    exact h.comp (Measurable.of_comap_le le_rfl)
  · refine (hp.quasiMeasurePreserving.ae hEq).mp (hD.mono fun ω hD hω => ?_)
    have hPoint (z t : ℝ) : φ z t ω = reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω) (z,t) := by
      have h := hω.2 (B ω) hD z (min t 0) (min_le_right _ _)
      change raw z (min t 0) (B ω) = _
      rw [h]
      have hClock : reversedCanonicalStoppedClock hβ (min t 0) = reversedCanonicalStoppedClock hβ t := by
        apply Subtype.ext
        simp only [coe_reversedCanonicalStoppedClock, min_eq_left (min_le_right t 0)]
      change reversedCanonicalUpwardPhase hβ hδ hX endpoint (p ω) (z,reversedCanonicalStoppedClock hβ (min t 0)) =
        reversedCanonicalUpwardPhase hβ hδ hX endpoint (p ω) (z,reversedCanonicalStoppedClock hβ t)
      rw [hClock]
    refine ⟨hω.1, hPoint, ?_, ?_⟩
    · have hφ : (fun v : ℝ × ℝ => φ v.1 v.2 ω) =
          reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω) :=
        funext fun v => hPoint v.1 v.2
      rw [hφ]
      exact (reversedCanonicalUpwardLogPhase hβ hδ hX endpoint (p ω)).continuous
    · intro z
      have hlim := tendsto_reversedCanonicalUpwardLogPhase_atBot hβ hδ hX endpoint (p ω) z
      have hpair : Tendsto (fun t : ℝ => (z,t)) atBot (𝓝 z ×ˢ atBot) := tendsto_const_nhds.prodMk tendsto_id
      exact (hlim.comp hpair).congr (fun t => (hPoint z t).symm)

/-- The physical terminal coordinates are the Brownian anchor coordinates.
The endpoint supplied to the Dirac path is independent of this identity. -/
theorem reversedCanonicalUpwardDiracPath_at_one (β δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    (reversedCanonicalUpwardDiracPath β δ X endpoint p).x 1 = X p 0 ∧
      (reversedCanonicalUpwardDiracPath β δ X endpoint p).y 1 = Real.exp (p.1 0) := by
  simp [reversedCanonicalUpwardDiracPath, reversedHyperbolicUpwardY, reversedHyperbolicPhysicalTime,
    hyperbolicHeight, extendOneSidedPath]

end SineBetaMom

end
