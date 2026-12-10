module

public import SineBetaMom.PhasePastBrownianProduct
public import SineBetaMom.PhaseSpectralLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

/-- Complete a negative-time planar Brownian phase reference using an
independent Brownian future. All terminal observations keep their original
joint law. The input contains only the phase equation up to time zero. -/
theorem exists_phaseModel_of_negativeBrownianReference {P : PhaseModel} [IsProbabilityMeasure P.law]
    {β δ : ℝ} {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μ)
    {B : P.Sample → OneSidedRealPath × OneSidedRealPath}
    (hBrownian : MeasurePreserving B P.law (μ.prod μ))
    (hNeg : ∀ t ≤ 0, ∀ ω, P.noise t ω = negativeBrownianDriver (B ω) t)
    (hPast : SolvesPhaseSDEOnPast P β δ 0)
    (hT : Measurable P.terminal) (hTlaw : P.law.map P.terminal = terminalLaw δ)
    (hI : IndepFun P.terminal B P.law)
    (hReg : ∀ᵐ ω ∂P.law, Continuous (fun x => P.phase x 0 ω) ∧
      ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    ∃ Q : PhaseModel, IsPhaseModel Q β δ ∧
      Q.law.map (phaseRationalIntervalCounts Q) = P.law.map (phaseRationalIntervalCounts P) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let ρ := P.law.prod (μ.prod μ)
  let D (z : P.Sample × (OneSidedRealPath × OneSidedRealPath)) := phaseBrownianWithFuture (B z.1) z.2
  let R := phaseModelWithDriverPath ρ D (fun x t z => P.phase x t z.1) (P.terminal ∘ Prod.fst)
  let : IsProbabilityMeasure R.law := inferInstanceAs (IsProbabilityMeasure ρ)
  let C := phaseModelWithDriverPath (twoSidedBrownianPathLaw μ) id (fun _ _ _ => 0) (fun _ => 0)
  let : IsProbabilityMeasure C.law := inferInstanceAs (IsProbabilityMeasure (twoSidedBrownianPathLaw μ))
  have hD : HasLaw D (twoSidedBrownianPathLaw μ) ρ :=
    hasLaw_phaseBrownianWithFuture.comp (hBrownian.prod (MeasurePreserving.id (μ.prod μ))).hasLaw
  have hDM : Measurable D := measurable_phaseBrownianWithFuture.comp
    ((hBrownian.measurable.comp measurable_fst).prodMk measurable_snd)
  have hNoiseC : IsBrownianNoise C := isBrownianNoise_twoSidedBrownianPathLaw hB _ _
  have hDlaw : ρ.map D = C.law.map id := by
    change ρ.map D = (twoSidedBrownianPathLaw μ).map id
    rw [Measure.map_id]
    exact hD.map_eq
  have hNoise : IsBrownianNoise R := isBrownianNoise_of_driverPathLaw hNoiseC
    measurable_id (Eventually.of_forall fun _ _ => rfl) hDM hDlaw _ _
  have hAgree (t : ℝ) (ht : t ≤ 0) (z : P.Sample × (OneSidedRealPath × OneSidedRealPath)) :
      D z t = P.noise t z.1 :=
    (phaseBrownianWithFuture_apply_of_nonpos _ _ ht).trans (hNeg t ht z.1).symm
  have hPastR : SolvesPhaseSDEOnPast R β δ 0 := solvesPhaseSDEOnPast_prod_of_agreement hAgree hPast
  obtain ⟨X, hEq, hSolve⟩ := exists_phase_extension_of_solvesPhaseSDEOnPast hNoise hPastR
  let S := phaseWithSameNoise R X
  let : IsProbabilityMeasure S.law := inferInstanceAs (IsProbabilityMeasure ρ)
  have hFirst : MeasurePreserving (@Prod.fst P.Sample (OneSidedRealPath × OneSidedRealPath)) ρ P.law :=
    measurePreserving_fst
  have hTmeas : Measurable S.terminal := hT.comp measurable_fst
  have hSLaw : S.law.map S.terminal = terminalLaw δ := by
    change ρ.map (P.terminal ∘ Prod.fst) = terminalLaw δ
    rw [← Measure.map_map hT hFirst.measurable, hFirst.map_eq, hTlaw]
  have hIndep : Indep (MeasurableSpace.comap S.terminal inferInstance) (allNoise S) S.law := by
    have hObs := indepFun_phaseTerminal_withFuture hBrownian hT hI
    rw [IndepFun_iff_Indep] at hObs
    apply indep_of_indep_of_le_right hObs
    change allNoise R ≤ MeasurableSpace.comap D inferInstance
    refine iSup_le fun t => ?_
    change noisePast (phaseModelWithDriverPath ρ D _ _) t ≤ _
    rw [noisePast_phaseModelWithDriverPath]
    exact MeasurableSpace.comap_mono (continuousDriverPast_le t)
  have hEq₀ (x : ℝ) (z : R.Sample) : S.phase x 0 z = P.phase x 0 z.1 := congrFun (hEq x 0 le_rfl) z
  have hPoints (z : R.Sample) : phasePoints S z = phasePoints P z.1 := by
    ext x
    change (∃ j : ℤ, S.phase x 0 z = S.terminal z + (2*Real.pi) * (j : ℝ)) ↔
      (∃ j : ℤ, P.phase x 0 z.1 = P.terminal z.1 + (2*Real.pi) * (j : ℝ))
    rw [hEq₀]
    rfl
  have hRegS : ∀ᵐ z ∂S.law, Continuous (fun x => S.phase x 0 z) ∧
      ∀ r : ℝ, (phasePoints S z ∩ Icc (-r) r).Finite := by
    filter_upwards [hFirst.quasiMeasurePreserving.ae hReg] with z hz
    rw [show (fun x => S.phase x 0 z) = _ from funext fun x => hEq₀ x z, hPoints z]
    exact hz
  obtain ⟨Q, hQ, _, hRat⟩ := exists_phaseModel_of_almostSureRegularity
    (P := S) ‹IsProbabilityMeasure S.law› hNoise hSolve hTmeas hSLaw hIndep hRegS
  have hPpast : noisePast P 0 ≤ P.space := by
    unfold noisePast
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hb => ?_
    have hM (t : ℝ) (ht : t ≤ 0) : Measurable (P.noise t) := by
      rw [show P.noise t = _ from funext (hNeg t ht)]
      exact (measurable_negativeBrownianDriver t).comp hBrownian.measurable
    exact ((hM b hb).sub (hM a (hab.trans hb))).comap_le
  have hObsP : Measurable (rationalTerminalPhase P) :=
    (Measurable.of_eval fun q : ℚ => (((hPast (q : ℝ)).1 0 le_rfl).1 0 ⟨le_rfl,le_rfl⟩).mono
      hPpast le_rfl).prodMk hT
  have hRlaw : S.law.map (rationalTerminalPhase S) = P.law.map (rationalTerminalPhase P) := by
    have hEqR : rationalTerminalPhase S = rationalTerminalPhase P ∘ Prod.fst := by
      funext z
      exact Prod.ext (funext fun q => hEq₀ (q : ℝ) z) rfl
    rw [hEqR]
    change ρ.map (rationalTerminalPhase P ∘ Prod.fst) = _
    rw [← Measure.map_map hObsP hFirst.measurable, hFirst.map_eq]
  refine ⟨Q,hQ,?_⟩
  rw [phaseRationalIntervalCounts_law_eq_rationalTerminalCounts (measurable_rationalTerminalPhase hQ)
    hQ.2.2.2.2.2.2.2, phaseRationalIntervalCounts_law_eq_rationalTerminalCounts hObsP hReg, hRat, hRlaw]

end SineBetaMom

end
