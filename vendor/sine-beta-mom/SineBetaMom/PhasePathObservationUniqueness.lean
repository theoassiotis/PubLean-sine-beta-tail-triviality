module

public import SineBetaMom.PhasePathObservationTransport
public import SineBetaMom.TerminalPhaseCounts

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

/-- The same-driver entrance uniqueness input sufficient for uniqueness in
law. It only asks for the terminal evaluation at each fixed spectral value. -/
def SameDriverTerminalPhaseUnique : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 ≤ δ → ∀ P : PhaseModel,
    IsProbabilityMeasure P.law → IsBrownianNoise P → SolvesPhaseSDE P β δ →
    ∀ φ : ℝ → ℝ → P.Sample → ℝ,
      SolvesPhaseSDE {P with phase := φ} β δ →
      ∀ spectral : ℝ, P.phase spectral 0 =ᵐ[P.law] φ spectral 0

/-- Lift same-driver uniqueness to the law of the whole rational terminal
phase array by putting both solutions on the same Brownian path law. -/
theorem terminalPhaseArrayLaw_eq_of_sameDriverTerminalPhaseUnique
    (hUnique : SameDriverTerminalPhaseUnique) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {P Q : PhaseModel} (hP : IsPhaseModel P β δ) (hQ : IsPhaseModel Q β δ) :
    P.law.map (fun ω (q : ℚ) => P.phase (q : ℝ) 0 ω) =
      Q.law.map (fun ω (q : ℚ) => Q.phase (q : ℝ) 0 ω) := by
  let : IsProbabilityMeasure P.law := hP.1
  let : IsProbabilityMeasure Q.law := hQ.1
  have hNoiseP := hP.2.1
  have hNoiseQ := hQ.2.1
  obtain ⟨B, hB, hBAE⟩ := exists_brownianPathObservation hNoiseP
  obtain ⟨D, hD, hDAE⟩ := exists_brownianPathObservation hNoiseQ
  let μ := P.law.map B
  let hμProb : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hPmap : μ.map id = P.law.map B := Measure.map_id
  have hQmap : μ.map id = Q.law.map D :=
    hPmap.trans (brownianPathObservation_law_eq hNoiseP hNoiseQ hB hD hBAE hDAE)
  let η (_ : BrownianDriverPath) : ℝ := 0
  obtain ⟨φ, hφ, hφLaw⟩ := exists_driverPathPhaseSolution hNoiseP hP.2.2.1
    hB hBAE measurable_id hPmap η (fun q : ℚ => (q : ℝ))
  obtain ⟨ψ, hψ, hψLaw⟩ := exists_driverPathPhaseSolution hNoiseQ hQ.2.2.1
    hD hDAE measurable_id hQmap η (fun q : ℚ => (q : ℝ))
  let T := phaseModelWithDriverPath μ id φ η
  have hT : IsBrownianNoise T :=
    isBrownianNoise_of_driverPathLaw hNoiseP hB hBAE measurable_id hPmap φ η
  have hEq : (fun ω (q : ℚ) => φ (q : ℝ) 0 ω) =ᵐ[μ] fun ω q => ψ (q : ℝ) 0 ω := by
    have hPoint (q : ℚ) := hUnique β δ hβ hδ T hμProb hT hφ ψ hψ (q : ℝ)
    filter_upwards [ae_all_iff.2 hPoint] with ω hω
    exact funext hω
  exact hφLaw.symm.trans ((Measure.map_congr hEq).trans hψLaw)

/-- The point-process uniqueness contract follows from same-driver
entrance uniqueness, with the terminal angle added by independence. -/
theorem phaseCountLawUnique_of_sameDriverTerminalPhaseUnique
    (hUnique : SameDriverTerminalPhaseUnique) : phaseCountLawUnique :=
  phaseCountLawUnique_of_terminalPhaseArrayLawUnique fun _ _ hβ hδ _ _ hP hQ =>
    terminalPhaseArrayLaw_eq_of_sameDriverTerminalPhaseUnique hUnique hβ hδ hP hQ

end SineBetaMom

end
