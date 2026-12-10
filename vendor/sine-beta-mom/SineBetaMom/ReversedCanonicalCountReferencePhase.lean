module

public import SineBetaMom.ReversedCanonicalCountReferenceSource

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

/-- The canonical compact-interval phase equation in probability on the
concrete independent Pearson and Brownian source. -/
def ReversedCanonicalCountResidualReference (μ : Measure OneSidedRealPath) : Prop :=
  ∀ (β δ : ℝ) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath) (hX : Measurable X),
    (∀ᵐ p ∂μ.prod μ, X p 0 = 0) →
    (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod μ)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) →
    let P := phaseModelWithDriverPath (reversedCanonicalCountSourceLaw μ δ) reversedCanonicalCountSourceDriver
      (fun _ _ _ => 0) reversedCanonicalCountSourceTerminal
    let Φ (z t : ℝ) (ω : ReversedCanonicalCountSource) :=
      reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) (reversedCanonicalCountSourcePast ω) (z,t)
    ∀ z a b, a ≤ b → b ≤ 0 → TendstoInMeasure P.law
      (fun n ω => Φ z b ω - Φ z a ω - (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω) atTop (fun _ => 0)

/-- The canonical phase equation in probability gives a genuine full
phase model with the upward operator's joint rational interval law. -/
theorem exists_phaseModel_of_reversedCanonicalCountResidual
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hResidual : ReversedCanonicalCountResidualReference μ)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∃ Q : PhaseModel, IsPhaseModel Q β δ ∧
      Q.law.map (phaseRationalIntervalCounts Q) =
      ((cjPearsonLaw (δ+1)).prod ((μ.prod μ).map (reversedCanonicalCountUpwardGeometry δ
        (fun p => hyperbolicHorizontalClockPath (-δ-1) p.1 p.2)))).map
        (reversedCanonicalCountGeometryCounts β) := by
  obtain ⟨X,hX,hX₀,hLeft,_⟩ := exists_hyperbolicWeightedProcess_rawPastRelativePath hB hB (-(δ+1/2))
  let ρ := μ.prod μ
  let ν := reversedCanonicalCountSourceLaw μ δ
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure ν := isProbabilityMeasure_reversedCanonicalCountSourceLaw hB hδ
  let p := reversedCanonicalCountSourcePast
  let B := reversedCanonicalCountSourceDriver
  let q := reversedCanonicalCountSourceEndpoint
  let η := reversedCanonicalCountSourceTerminal
  let Φ (z t : ℝ) (ω : ReversedCanonicalCountSource) :=
    reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) (p ω) (z,t)
  have hp : MeasurePreserving p ν ρ := measurePreserving_reversedCanonicalCountSourcePast hB hδ
  have hD : ∀ᵐ ω ∂ν, ∀ t ≤ 0, B ω t = reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t) :=
    Eventually.of_forall fun ω _t ht => reversedCanonicalCountSourceDriver_eq_source ω ht
  obtain ⟨φ,hAdapt,hEq⟩ :=
    exists_adapted_reversedCanonicalUpwardLogPhase hB hB hβ hδ hX hX₀ hLeft (fun _ => 0) hp hD η
  let P := phaseModelWithDriverPath ν B φ η
  let : IsProbabilityMeasure P.law := inferInstanceAs (IsProbabilityMeasure ν)
  have hNoise : IsBrownianNoise P := isBrownianNoise_reversedCanonicalCountSource hB hδ φ
  have hEq' : ∀ᵐ ω ∂P.law, ∀ z t, t ≤ 0 → Φ z t ω = P.phase z t ω :=
    hEq.mono fun _ h z t _ => (h.2.1 z t).symm
  have hCont (z : ℝ) : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => Φ z t ω) (Iic 0) ∧
      Tendsto (fun t => Φ z t ω) atBot (𝓝 0) := by
    apply Eventually.of_forall
    intro ω
    have hc := (reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) (p ω)).continuous.comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (z,t)))
    have ht := tendsto_reversedCanonicalUpwardLogPhase_atBot hβ hδ hX (fun _ => 0) (p ω) z
    exact ⟨hc.continuousOn, ht.comp (tendsto_const_nhds.prodMk tendsto_id)⟩
  have hProb : ∀ z a b, a ≤ b → b ≤ 0 → TendstoInMeasure P.law
      (fun n ω => Φ z b ω - Φ z a ω - (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω) atTop (fun _ => 0) :=
    hResidual β δ hβ hδ X hX hX₀ hLeft
  have hPast : SolvesPhaseSDEOnPast P β δ 0 :=
    solvesPhaseSDEOnPast_of_tendstoInMeasure_phaseResidual_of_ae_eq hNoise hAdapt hEq' hCont hProb
  have hT := measurePreserving_reversedCanonicalCountSourceTerminal hB δ
  have hSigned := measurePreserving_reversedCanonicalCountSourceSignedPast hB hδ
  have hIndep := indepFun_reversedCanonicalCountSourceTerminal_signedPast hB hδ
  have hNeg (t : ℝ) (ht : t ≤ 0) (ω : P.Sample) :
      P.noise t ω = negativeBrownianDriver (reversedCanonicalCountSourceSignedPast ω) t :=
    reversedCanonicalCountSourceDriver_apply_of_nonpos ω ht
  let O (ω : P.Sample) : ℝ × HyperbolicEndpointGeometryPath :=
    (q ω, reversedCanonicalCountUpwardGeometry δ X (p ω))
  have hAll : ∀ᵐ ω ∂P.law,
      (Continuous (fun z => P.phase z 0 ω) ∧ ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) ∧
      phaseRationalIntervalCounts P ω = reversedCanonicalCountGeometryCounts β (O ω) := by
    have h₀ : ∀ᵐ r ∂ρ, r.1 0 = 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hB.eval_zero_ae_eq_zero
    filter_upwards [hEq, hp.quasiMeasurePreserving.ae hX₀, hp.quasiMeasurePreserving.ae h₀] with ω hω h0 hB0
    obtain ⟨hFin,hCounts⟩ := reversedCanonicalCountGeometryCounts_eq_terminal hβ hδ hX (p ω) (q ω) h0 hB0 hω.1
    let pts : Set ℝ := {z | ∃ j : ℤ, Φ z 0 ω = cjTerminalPhase (q ω) + 2*Real.pi*(j : ℝ)}
    have he : phasePoints P ω = pts := by
      ext z
      change (∃ j : ℤ, φ z 0 ω = η ω + 2*Real.pi*(j : ℝ)) ↔ _
      rw [hω.2.1 z 0]
      rfl
    have hC : Continuous (fun z => P.phase z 0 ω) :=
      hω.2.2.1.comp (continuous_id.prodMk continuous_const)
    refine ⟨⟨hC, fun R => he.symm ▸ hFin R⟩, ?_⟩
    funext ab
    change (phasePoints P ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal = _
    rw [he]
    exact (hCounts ab).symm
  obtain ⟨Q,hQ,hQlaw⟩ := exists_phaseModel_of_negativeBrownianReference hB hSigned hNeg hPast
    hT.measurable hT.map_eq hIndep (hAll.mono fun _ h => h.1)
  refine ⟨Q,hQ,hQlaw.trans ?_⟩
  have hO := measurePreserving_reversedCanonicalCountSource_joint hB δ
    (measurable_reversedCanonicalCountUpwardGeometry δ hX)
  have hClock := map_reversedCanonicalCountUpwardGeometry_eq_clock hB hB δ hX hX₀ hLeft
  have hL : P.law.map O = ((cjPearsonLaw (δ+1)).prod ((μ.prod μ).map
      (reversedCanonicalCountUpwardGeometry δ (fun r => hyperbolicHorizontalClockPath (-δ-1) r.1 r.2)))) := by
    change ν.map O = _
    rw [← hClock]
    exact hO.map_eq
  calc
    P.law.map (phaseRationalIntervalCounts P) = P.law.map (reversedCanonicalCountGeometryCounts β ∘ O) :=
      Measure.map_congr (hAll.mono fun _ h => h.2)
    _ = (P.law.map O).map (reversedCanonicalCountGeometryCounts β) :=
      (Measure.map_map (measurable_reversedCanonicalCountGeometryCounts β) hO.measurable).symm
    _ = _ := by rw [hL]

end SineBetaMom

end
