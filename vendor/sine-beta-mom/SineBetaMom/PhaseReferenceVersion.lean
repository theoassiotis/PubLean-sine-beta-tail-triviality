module

public import SineBetaMom.PhasePullback
public import SineBetaMom.TerminalPhaseCounts

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Restrict a raw phase construction to a measurable event of probability
one. This preserves its natural noise past, exact left-sum contract and whole
point-process law and gives measurable counts on the entire new space. -/
theorem exists_phaseModel_of_almostSureRegularity {P : PhaseModel} {β δ : ℝ}
    (hProb : IsProbabilityMeasure P.law) (hNoise : IsBrownianNoise P)
    (hSDE : SolvesPhaseSDE P β δ) (hT : Measurable P.terminal)
    (hLaw : P.law.map P.terminal = terminalLaw δ)
    (hI : Indep (MeasurableSpace.comap P.terminal inferInstance) (allNoise P) P.law)
    (hRegular : ∀ᵐ ω ∂P.law, Continuous (fun spectral => P.phase spectral 0 ω) ∧
      ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    ∃ Q : PhaseModel, IsPhaseModel Q β δ ∧
      Q.law.map (phasePointObservation Q) = P.law.map (phasePointObservation P) ∧
      Q.law.map (rationalTerminalPhase Q) = P.law.map (rationalTerminalPhase P) := by
  obtain ⟨s, hs, hMeasSet, hSub⟩ := hRegular.exists_measurable_mem
  let ν := P.law.comap ((↑) : s → P.Sample)
  have hF : MeasurePreserving ((↑) : s → P.Sample) ν P.law :=
    ⟨measurable_subtype_coe, (map_comap_subtype_coe hMeasSet _).trans
      (Measure.restrict_eq_self_of_ae_mem hs)⟩
  let Q := P.pullback ν ((↑) : s → P.Sample)
  have hTerminal := measurable_rationalTerminalPhase_of_adapted hNoise hSDE hT
  let M := pointMeasureFromTerminal ∘ rationalTerminalPhase P
  have hM : Measurable M := measurable_pointMeasureFromTerminal.comp hTerminal
  have hAgreement (ω : s) : M ↑ω = phasePointObservation Q ω := by
    have hEq : phasePointObservation Q ω = phasePointObservation P ↑ω := by
      ext A hA
      rw [phasePointObservation_apply Q ω hA, phasePointObservation_apply P ↑ω hA]
      rfl
    exact (pointMeasureFromTerminal_eq_of_continuous_localFinite (hSub ω ω.2).1
      (hSub ω ω.2).2).trans hEq.symm
  have hCounts (A : Set ℝ) (hA : MeasurableSet A) : Measurable (pointCount Q A) := by
    have hEq : pointCount Q A = fun ω : s => M ↑ω A := by
      funext ω
      exact (phasePointObservation_apply Q ω hA).symm.trans
        (congrArg (fun ρ : Measure ℝ => ρ A) (hAgreement ω)).symm
    rw [hEq]
    exact ((Measure.measurable_coe hA).comp hM).comp measurable_subtype_coe
  have hQ : IsPhaseModel Q β δ :=
    isPhaseModel_pullback_of_counts hF hProb hNoise hSDE hT hLaw hI hCounts hRegular
  refine ⟨Q, hQ, ?_, ?_⟩
  · have hAe : M =ᵐ[P.law] phasePointObservation P := by
      filter_upwards [hs] with ω hω
      exact pointMeasureFromTerminal_eq_of_continuous_localFinite
        (hSub ω hω).1 (hSub ω hω).2
    rw [← Measure.map_congr hAe]
    change ν.map (fun ω : s => phasePointObservation Q ω) = P.law.map M
    rw [← Measure.map_congr (Eventually.of_forall hAgreement)]
    change ν.map (M ∘ ((↑) : s → P.Sample)) = P.law.map M
    rw [← Measure.map_map hM hF.measurable, hF.map_eq]
  · change ν.map (rationalTerminalPhase P ∘ ((↑) : s → P.Sample)) = _
    rw [← Measure.map_map hTerminal hF.measurable, hF.map_eq]

end SineBetaMom

end
