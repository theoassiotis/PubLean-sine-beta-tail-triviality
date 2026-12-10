module

public import SineBetaMom.PhaseEntranceSpectralOrder
public import SineBetaMom.PhasePullback
public import SineBetaMom.PhaseNormalization
public import SineBetaMom.BrownianNoiseExistence
import SineBetaMom.BrownianNoiseExistenceContinuous

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

/-- Add the exact independent terminal angle to any realization of the
phase noise. The full noise past is still the pullback of the old past. -/
noncomputable def PhaseModel.withIndependentTerminal (P : PhaseModel) (δ : ℝ) : PhaseModel :=
  { P.pullback (P.law.prod (terminalLaw δ)) Prod.fst with terminal := Prod.snd }

theorem allNoise_withIndependentTerminal (P : PhaseModel) (δ : ℝ) :
    allNoise (P.withIndependentTerminal δ) = (allNoise P).comap Prod.fst :=
  allNoise_pullback (P.law.prod (terminalLaw δ)) Prod.fst

theorem indep_terminal_withIndependentTerminal (P : PhaseModel) [IsProbabilityMeasure P.law]
    {δ : ℝ} (hδ : 0 ≤ δ) (hP : IsBrownianNoise P) :
    Indep (MeasurableSpace.comap (P.withIndependentTerminal δ).terminal inferInstance)
      (allNoise (P.withIndependentTerminal δ)) (P.withIndependentTerminal δ).law := by
  let : IsProbabilityMeasure (terminalLaw δ) := terminalLaw_isProbabilityMeasure hδ
  change Indep (MeasurableSpace.comap (Prod.snd : P.Sample × ℝ → ℝ) inferInstance)
    (allNoise (P.pullback (P.law.prod (terminalLaw δ)) Prod.fst)) (P.law.prod (terminalLaw δ))
  rw [allNoise_pullback, Indep_iff]
  intro A B hA hB
  obtain ⟨a, ha, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  obtain ⟨b, hb, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hb' : MeasurableSet b := (iSup_le fun t => noisePast_le_space hP t) b hb
  change (P.law.prod (terminalLaw δ)) ((Prod.snd ⁻¹' a) ∩ (Prod.fst ⁻¹' b)) =
    (P.law.prod (terminalLaw δ)) (Prod.snd ⁻¹' a) * (P.law.prod (terminalLaw δ)) (Prod.fst ⁻¹' b)
  rw [show (Prod.snd ⁻¹' a) ∩ (Prod.fst ⁻¹' b) = b ×ˢ a by ext p; simp [and_comm], Measure.prod_prod]
  have hf := (measurePreserving_fst (μ := P.law) (ν := terminalLaw δ)).measure_preimage hb'.nullMeasurableSet
  have hs := (measurePreserving_snd (μ := P.law) (ν := terminalLaw δ)).measure_preimage ha.nullMeasurableSet
  rw [hf, hs, mul_comm]

theorem brownianNoise_withIndependentTerminal (P : PhaseModel) {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : IsBrownianNoise P) : IsBrownianNoise (P.withIndependentTerminal δ) := by
  let : IsProbabilityMeasure (terminalLaw δ) := terminalLaw_isProbabilityMeasure hδ
  exact isBrownianNoise_pullback (P := P) (f := Prod.fst)
    (measurePreserving_fst (μ := P.law) (ν := terminalLaw δ)) hP

/-- The raw strong phase equation, its entrance, and the independent
terminal law all hold together for real nonnegative tilt. -/
theorem exists_ordered_phaseSDE_with_independent_terminal {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∃ Q : PhaseModel, IsProbabilityMeasure Q.law ∧ IsBrownianNoise Q ∧ SolvesPhaseSDE Q β δ ∧
      Measurable Q.terminal ∧ Measure.map Q.terminal Q.law = terminalLaw δ ∧
      Indep (MeasurableSpace.comap Q.terminal inferInstance) (allNoise Q) Q.law ∧
      ∀ᵐ ω ∂Q.law, ∀ t : ℝ, Monotone (fun x : ℚ => Q.phase (x : ℝ) t ω) := by
  obtain ⟨μ, hμ, hW⟩ := exists_oneSidedBrownianPathLaw
  let : IsProbabilityMeasure μ := hμ
  let : IsProbabilityMeasure (terminalLaw δ) := terminalLaw_isProbabilityMeasure hδ
  let P := phaseModelWithDriverPath (twoSidedBrownianPathLaw μ) id (fun _ _ _ => 0) (fun _ => 0)
  have hP : IsBrownianNoise P := isBrownianNoise_twoSidedBrownianPathLaw hW _ _
  let : IsProbabilityMeasure P.law := inferInstanceAs (IsProbabilityMeasure (twoSidedBrownianPathLaw μ))
  let O := P.withIndependentTerminal δ
  let : IsProbabilityMeasure O.law := inferInstanceAs (IsProbabilityMeasure (P.law.prod (terminalLaw δ)))
  have hO : IsBrownianNoise O := brownianNoise_withIndependentTerminal P hδ hP
  let Q := phaseWithSameNoise O (phaseEntranceAllSpectra O β δ)
  have hS : SolvesPhaseSDE Q β δ := solvesPhaseSDE_phaseEntranceAllSpectra hO hβ hδ
  refine ⟨Q,inferInstanceAs (IsProbabilityMeasure O.law),hO,hS,measurable_snd,?_,?_,?_⟩
  · exact (measurePreserving_snd (μ := P.law) (ν := terminalLaw δ)).map_eq
  · exact indep_terminal_withIndependentTerminal P hδ hP
  · exact ae_phaseEntrance_rationalMonotone hO hβ hδ

theorem exists_phaseSDE_with_independent_terminal {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∃ Q : PhaseModel, IsProbabilityMeasure Q.law ∧ IsBrownianNoise Q ∧ SolvesPhaseSDE Q β δ ∧
      Measurable Q.terminal ∧ Measure.map Q.terminal Q.law = terminalLaw δ ∧
      Indep (MeasurableSpace.comap Q.terminal inferInstance) (allNoise Q) Q.law := by
  obtain ⟨Q,hProb,hNoise,hSDE,hTerminal,hLaw,hIndep,_⟩ :=
    exists_ordered_phaseSDE_with_independent_terminal hβ hδ
  exact ⟨Q,hProb,hNoise,hSDE,hTerminal,hLaw,hIndep⟩

end SineBetaMom

end
