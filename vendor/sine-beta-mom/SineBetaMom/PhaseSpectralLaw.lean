module

public import SineBetaMom.PhaseSpectralRegularization

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The rational records which extend to a continuous spectral phase with
locally finite level sets at the recorded angle. -/
def regularRationalTerminalSet : Set RationalTerminalPhase :=
  {u | u.1 ∈ Set.range (rationalPathEvaluation : C(ℝ, ℝ) → ℚ → ℝ) ∧
    ∀ n : ℕ, pointMeasureFromTerminal u (Icc (-(n : ℝ)) n) < ∞}

theorem measurableSet_regularRationalTerminalSet : MeasurableSet regularRationalTerminalSet := by
  let v : C(ℝ, ℝ) → ℚ → ℝ := rationalPathEvaluation
  have hv : MeasurableEmbedding v := rationalPathEvaluation_measurableEmbedding
  have hEq : regularRationalTerminalSet = (Prod.fst ⁻¹' Set.range v) ∩
      ⋂ n : ℕ, {u : RationalTerminalPhase | pointMeasureFromTerminal u (Icc (-(n : ℝ)) n) < ∞} := by
    ext u
    simp [regularRationalTerminalSet, v]
  rw [hEq]
  exact (hv.measurableSet_range.preimage measurable_fst).inter (MeasurableSet.iInter fun n =>
    measurableSet_lt ((Measure.measurable_coe measurableSet_Icc).comp measurable_pointMeasureFromTerminal)
      measurable_const)

theorem rationalTerminalPhase_mem_regular_of_continuous_localFinite {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω))
    (hLocal : ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    rationalTerminalPhase P ω ∈ regularRationalTerminalSet := by
  refine ⟨⟨⟨_, hCont⟩, rfl⟩, ?_⟩
  intro n
  rw [pointMeasureFromTerminal_eq_of_continuous_localFinite hCont hLocal,
    phasePointObservation_apply P ω measurableSet_Icc]
  exact ENat.toENNReal_lt_top.mpr (hLocal n).encard_lt_top

theorem exists_rationalSpectralExtension_of_regular {P : PhaseModel} {ω : P.Sample}
    (h : rationalTerminalPhase P ω ∈ regularRationalTerminalSet) :
    ∃ f : C(ℝ, ℝ), (∀ q : ℚ, f (q : ℝ) = P.phase (q : ℝ) 0 ω) ∧
      ∀ R : ℝ, (terminalPhaseLevelSet f (P.terminal ω) ∩ Icc (-R) R).Finite := by
  obtain ⟨⟨f, hf⟩, hfin⟩ := h
  have hR (q : ℚ) : f (q : ℝ) = P.phase (q : ℝ) 0 ω := congrFun hf q
  let Q := phaseWithSameNoise P (fun x _ _ => f x)
  have hEq : rationalTerminalPhase Q ω = rationalTerminalPhase P ω := Prod.ext hf rfl
  refine ⟨f, hR, ?_⟩
  exact phasePoints_locallyFinite_of_pointMeasureFromTerminal (P := Q) (ω := ω) f.continuous
    (fun n => hEq.symm ▸ hfin n)

/-- Joint counts on rational open intervals, recovered measurably from the
rational spectral record and the terminal angle. -/
noncomputable def rationalTerminalCounts (u : RationalTerminalPhase) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  pointMeasureFromTerminal u (Ioo (ab.1 : ℝ) (ab.2 : ℝ))

theorem measurable_rationalTerminalCounts : Measurable rationalTerminalCounts :=
  Measurable.of_eval fun _ =>
    (Measure.measurable_coe measurableSet_Ioo).comp measurable_pointMeasureFromTerminal

theorem phaseRationalIntervalCounts_law_eq_rationalTerminalCounts {P : PhaseModel}
    (hM : Measurable (rationalTerminalPhase P))
    (hReg : ∀ᵐ ω ∂P.law, Continuous (fun x => P.phase x 0 ω) ∧
      ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    P.law.map (phaseRationalIntervalCounts P) = (P.law.map (rationalTerminalPhase P)).map rationalTerminalCounts := by
  rw [Measure.map_map measurable_rationalTerminalCounts hM]
  apply Measure.map_congr
  filter_upwards [hReg] with ω hω
  funext ab
  change pointCount P (Ioo (ab.1 : ℝ) (ab.2 : ℝ)) ω =
    pointMeasureFromTerminal (rationalTerminalPhase P ω) (Ioo (ab.1 : ℝ) (ab.2 : ℝ))
  rw [pointMeasureFromTerminal_eq_of_continuous_localFinite hω.1 hω.2,
    phasePointObservation_apply P ω measurableSet_Ioo]

/-- A terminal spectral representation on any comparison space transfers
the simultaneous phase regularity and the joint count law to an exact
strong `IsPhaseModel`, using only equality of the rational terminal data. -/
theorem exists_phaseModel_of_rationalTerminalLaw {P S : PhaseModel} [IsProbabilityMeasure P.law]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    (hT : Measurable P.terminal) (hLaw : P.law.map P.terminal = terminalLaw δ)
    (hI : Indep (MeasurableSpace.comap P.terminal inferInstance) (allNoise P) P.law)
    (hObs : Measurable (rationalTerminalPhase S))
    (hReg : ∀ᵐ ω ∂S.law, Continuous (fun x => S.phase x 0 ω) ∧
      ∀ R : ℝ, (phasePoints S ω ∩ Icc (-R) R).Finite)
    (hEqual : P.law.map (rationalTerminalPhase P) = S.law.map (rationalTerminalPhase S)) :
    ∃ Q : PhaseModel, IsPhaseModel Q β δ ∧
      Q.law.map (phaseRationalIntervalCounts Q) = S.law.map (phaseRationalIntervalCounts S) := by
  have hObsP := measurable_rationalTerminalPhase_of_adapted hNoise hSDE hT
  have hSAe : ∀ᵐ u ∂S.law.map (rationalTerminalPhase S), u ∈ regularRationalTerminalSet :=
    (mem_ae_map_iff hObs.aemeasurable measurableSet_regularRationalTerminalSet).2
      (hReg.mono fun _ hw => rationalTerminalPhase_mem_regular_of_continuous_localFinite hw.1 hw.2)
  rw [← hEqual] at hSAe
  have hPAe : ∀ᵐ ω ∂P.law, rationalTerminalPhase P ω ∈ regularRationalTerminalSet :=
    ae_of_ae_map hObsP.aemeasurable hSAe
  obtain ⟨Q, hQ, hQlaw⟩ := exists_phaseModel_of_rationalSpectralExtension hβ hδ hNoise hSDE hT hLaw hI
    (hPAe.mono fun _ h => exists_rationalSpectralExtension_of_regular h)
  refine ⟨Q, hQ, ?_⟩
  rw [phaseRationalIntervalCounts_law_eq_rationalTerminalCounts (measurable_rationalTerminalPhase hQ)
    hQ.2.2.2.2.2.2.2, phaseRationalIntervalCounts_law_eq_rationalTerminalCounts hObs hReg, hQlaw, hEqual]

end SineBetaMom

end
