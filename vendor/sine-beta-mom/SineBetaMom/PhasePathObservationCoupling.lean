module

public import SineBetaMom.PhasePathObservation
public import SineBetaMom.CouplingTransfer

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- The driver and countably many phase paths, with the compact-open Borel laws. -/
abbrev JointPhasePathSpace (ι : Type*) := BrownianDriverPath × (ι → C(ℝ, ℝ))

/-- A joint continuous-path observation agreeing simultaneously with the
driver and the indicated phase trajectories. -/
structure JointPhasePathObservation (P : PhaseModel) {ι : Type*} (spectral : ι → ℝ) where
  observe : P.Sample → JointPhasePathSpace ι
  measurable_observe : Measurable observe
  ae_eq : ∀ᵐ ω ∂P.law,
    (∀ t, (observe ω).1 t = P.noise t ω) ∧
      ∀ i t, (observe ω).2 i t = P.phase (spectral i) t ω

theorem exists_jointPhasePathObservation {ι : Type*} [Countable ι]
    {P : PhaseModel} (hN : IsBrownianNoise P) {β δ : ℝ} (hS : SolvesPhaseSDE P β δ)
    (spectral : ι → ℝ) : Nonempty (JointPhasePathObservation P spectral) := by
  obtain ⟨B, hB, hEqB⟩ := exists_brownianPathObservation hN
  obtain ⟨Φ, hΦ, hEqΦ⟩ := exists_spectralPhasePathArray hN hS spectral
  exact ⟨⟨fun ω => (B ω, Φ ω), hB.prodMk hΦ, hEqB.and hEqΦ⟩⟩

/-- Couple joint observations from arbitrary original sample spaces by matching
their Brownian paths on the standard Borel observation spaces. -/
theorem JointPhasePathObservation.exists_commonDriverCoupling {ι : Type*} [Countable ι]
    {P Q : PhaseModel} [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law]
    (hP : IsBrownianNoise P) (hQ : IsBrownianNoise Q) {spectral : ι → ℝ}
    (X : JointPhasePathObservation P spectral) (Y : JointPhasePathObservation Q spectral) :
    ∃ ρ : Measure (JointPhasePathSpace ι × JointPhasePathSpace ι),
      MeasurePreserving Prod.fst ρ (P.law.map X.observe) ∧
        MeasurePreserving Prod.snd ρ (Q.law.map Y.observe) ∧
        ∀ᵐ z ∂ρ, z.1.1 = z.2.1 := by
  let μ := P.law.map X.observe
  let ν := Q.law.map Y.observe
  let e : JointPhasePathSpace ι → BrownianDriverPath := Prod.fst
  have he : Measurable e := measurable_fst
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff X.measurable_observe.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff Y.measurable_observe.aemeasurable).2 inferInstance
  have hDrivers : μ.map e = ν.map e := by
    rw [Measure.map_map he X.measurable_observe, Measure.map_map he Y.measurable_observe]
    exact brownianPathObservation_law_eq hP hQ
      (he.comp X.measurable_observe) (he.comp Y.measurable_observe)
      (X.ae_eq.mono fun _ h => h.1) (Y.ae_eq.mono fun _ h => h.1)
  exact exists_observationCoupling μ ν he he hDrivers

/-- Equality of the two rational-spectral terminal arrays on a common-driver
coupling gives equality of the original rational-spectral terminal laws. -/
theorem JointPhasePathObservation.terminalArray_law_eq_of_coupling {ι : Type*} [Countable ι]
    {P Q : PhaseModel} {spectral : ι → ℝ}
    (X : JointPhasePathObservation P spectral) (Y : JointPhasePathObservation Q spectral)
    {ρ : Measure (JointPhasePathSpace ι × JointPhasePathSpace ι)}
    (hP : MeasurePreserving Prod.fst ρ (P.law.map X.observe))
    (hQ : MeasurePreserving Prod.snd ρ (Q.law.map Y.observe))
    (hAgree : ∀ᵐ z ∂ρ, ∀ i, z.1.2 i 0 = z.2.2 i 0) :
    P.law.map (fun ω i => P.phase (spectral i) 0 ω) =
      Q.law.map (fun ω i => Q.phase (spectral i) 0 ω) := by
  let T (x : JointPhasePathSpace ι) (i : ι) := x.2 i 0
  have hT : Measurable T :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval 0).comp
      ((measurable_pi_apply i).comp measurable_snd)
  have hXA : T ∘ X.observe =ᵐ[P.law] fun ω i => P.phase (spectral i) 0 ω := by
    filter_upwards [X.ae_eq] with ω hω
    funext i
    exact hω.2 i 0
  have hYA : T ∘ Y.observe =ᵐ[Q.law] fun ω i => Q.phase (spectral i) 0 ω := by
    filter_upwards [Y.ae_eq] with ω hω
    funext i
    exact hω.2 i 0
  have hA : T ∘ Prod.fst =ᵐ[ρ] T ∘ Prod.snd := by
    filter_upwards [hAgree] with z hz
    exact funext hz
  rw [← Measure.map_congr hXA, ← Measure.map_congr hYA,
    ← Measure.map_map hT X.measurable_observe, ← Measure.map_map hT Y.measurable_observe,
    ← hP.map_eq, ← hQ.map_eq, Measure.map_map hT hP.measurable, Measure.map_map hT hQ.measurable]
  exact Measure.map_congr hA

end SineBetaMom

end
