module

public import SineBetaMom.PhaseTimeTranslationEquation
public import SineBetaMom.PhaseEntranceUniqueness
public import SineBetaMom.PhasePathObservationTransport
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

/-- The terminal phase array has a unique law for any countable set of
spectral parameters. Only the Brownian driver and the entrance equation
are needed for these phase observations. -/
theorem terminalPhaseArrayLaw_eq_of_solvesPhaseSDE {P Q : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law] {β δ : ℝ} (hδ : 0 ≤ δ)
    (hNoiseP : IsBrownianNoise P) (hP : SolvesPhaseSDE P β δ)
    (hNoiseQ : IsBrownianNoise Q) (hQ : SolvesPhaseSDE Q β δ)
    {ι : Type*} [Countable ι] (spectral : ι → ℝ) :
    P.law.map (fun ω i => P.phase (spectral i) 0 ω) =
      Q.law.map (fun ω i => Q.phase (spectral i) 0 ω) := by
  obtain ⟨B, hB, hBAE⟩ := exists_brownianPathObservation hNoiseP
  obtain ⟨D, hD, hDAE⟩ := exists_brownianPathObservation hNoiseQ
  let μ := P.law.map B
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hPmap : μ.map id = P.law.map B := Measure.map_id
  have hQmap : μ.map id = Q.law.map D :=
    hPmap.trans (brownianPathObservation_law_eq hNoiseP hNoiseQ hB hD hBAE hDAE)
  let η (_ : BrownianDriverPath) : ℝ := 0
  obtain ⟨φ, hφ, hφLaw⟩ := exists_driverPathPhaseSolution hNoiseP hP
    hB hBAE measurable_id hPmap η spectral
  obtain ⟨ψ, hψ, hψLaw⟩ := exists_driverPathPhaseSolution hNoiseQ hQ
    hD hDAE measurable_id hQmap η spectral
  let T := phaseModelWithDriverPath μ id φ η
  let : IsProbabilityMeasure T.law := ‹IsProbabilityMeasure μ›
  have hT : IsBrownianNoise T :=
    isBrownianNoise_of_driverPathLaw hNoiseP hB hBAE measurable_id hPmap φ η
  have hEq : (fun ω i => φ (spectral i) 0 ω) =ᵐ[μ] fun ω i => ψ (spectral i) 0 ω := by
    have hPoint (i : ι) : ∀ᵐ ω ∂μ, φ (spectral i) 0 ω = ψ (spectral i) 0 ω :=
      (ae_phase_eq_of_same_noise_entrance (P := T) hT hδ hφ hψ (spectral i)).mono
        fun _ h => h 0
    filter_upwards [ae_all_iff.2 hPoint] with ω hω
    exact funext hω
  exact hφLaw.symm.trans ((Measure.map_congr hEq).trans hψLaw)

/-- At any fixed real time the phase array is uniquely distributed, on
arbitrary probability realizations of the entrance equation. -/
theorem phaseArrayLaw_eq_at_time_of_solvesPhaseSDE {P Q : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law] {β δ : ℝ} (hδ : 0 ≤ δ)
    (hNoiseP : IsBrownianNoise P) (hP : SolvesPhaseSDE P β δ)
    (hNoiseQ : IsBrownianNoise Q) (hQ : SolvesPhaseSDE Q β δ)
    {ι : Type*} [Countable ι] (spectral : ι → ℝ) (u : ℝ) :
    P.law.map (fun ω i => P.phase (spectral i) u ω) =
      Q.law.map (fun ω i => Q.phase (spectral i) u ω) := by
  have h := terminalPhaseArrayLaw_eq_of_solvesPhaseSDE hδ
    (isBrownianNoise_phaseModelTimeTranslate hNoiseP β u) (solvesPhaseSDE_phaseModelTimeTranslate hP u)
    (isBrownianNoise_phaseModelTimeTranslate hNoiseQ β u) (solvesPhaseSDE_phaseModelTimeTranslate hQ u)
    (fun i => spectral i * Real.exp (β*u/4))
  simpa only [phaseModelTimeTranslate, phaseTimeTranslate_spectral_cancel, zero_add] using h

theorem phaseLaw_eq_at_time_of_solvesPhaseSDE {P Q : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law] {β δ : ℝ} (hδ : 0 ≤ δ)
    (hNoiseP : IsBrownianNoise P) (hP : SolvesPhaseSDE P β δ)
    (hNoiseQ : IsBrownianNoise Q) (hQ : SolvesPhaseSDE Q β δ) (spectral u : ℝ) :
    P.law.map (P.phase spectral u) = Q.law.map (Q.phase spectral u) := by
  let F (ω : P.Sample) (_ : Unit) := P.phase spectral u ω
  let G (ω : Q.Sample) (_ : Unit) := Q.phase spectral u ω
  let E (a : Unit → ℝ) := a ()
  have hF : Measurable F := Measurable.of_eval fun _ =>
    ((hP spectral).1 u).mono (noisePast_le_space hNoiseP u) le_rfl
  have hG : Measurable G := Measurable.of_eval fun _ =>
    ((hQ spectral).1 u).mono (noisePast_le_space hNoiseQ u) le_rfl
  have hE : Measurable E := measurable_pi_apply ()
  have he : P.law.map F = Q.law.map G :=
    phaseArrayLaw_eq_at_time_of_solvesPhaseSDE hδ hNoiseP hP hNoiseQ hQ (fun _ : Unit => spectral) u
  have h := congrArg (Measure.map E) he
  rw [Measure.map_map hE hF, Measure.map_map hE hG] at h
  exact h

/-- Shift the time of a phase observation by `s`, or equivalently rescale
its spectral parameter by `exp (β*s/4)`. -/
theorem phaseLaw_add_time {P : PhaseModel} [IsProbabilityMeasure P.law] {β δ : ℝ} (hδ : 0 ≤ δ)
    (hNoise : IsBrownianNoise P) (hP : SolvesPhaseSDE P β δ) (spectral u s : ℝ) :
    P.law.map (P.phase spectral (u+s)) =
      P.law.map (P.phase (spectral * Real.exp (β*s/4)) u) := by
  have h := phaseLaw_eq_at_time_of_solvesPhaseSDE hδ
    (isBrownianNoise_phaseModelTimeTranslate hNoise β s) (solvesPhaseSDE_phaseModelTimeTranslate hP s)
    hNoise hP (spectral * Real.exp (β*s/4)) u
  simpa only [phaseModelTimeTranslate, phaseTimeTranslate_spectral_cancel] using h

/-- The phase marginal scaling at the Hua–Pickrell parameter relation
`β = 2*a`, `δ = a`, in the real phase convention. -/
theorem phaseLaw_bkt_entrance_scaling {P : PhaseModel} [IsProbabilityMeasure P.law] {a : ℝ} (ha : 0 < a)
    (hNoise : IsBrownianNoise P) (hP : SolvesPhaseSDE P (2*a) a) (x u : ℝ) :
    P.law.map (P.phase x u) = P.law.map (P.phase (x * Real.exp (a*u/2)) 0) := by
  simpa only [zero_add, show 2*a*u/4 = a*u/2 by ring] using
    phaseLaw_add_time ha.le hNoise hP x 0 u

end SineBetaMom

end
