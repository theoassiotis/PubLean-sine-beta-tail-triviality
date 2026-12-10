module

public import SineBetaMom.BrownianCylinderLaw
public import SineBetaMom.ZetaPositivity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Rat

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set

namespace SineBetaMom

open scoped Uniformity

/-- The compact-open topology on paths is Polish for a complete, second-countable
metric state space. -/
instance continuousPath_polishSpace (E : Type*) [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] : PolishSpace C(ℝ, E) where
  toSecondCountableTopology := inferInstance
  toIsCompletelyMetrizableSpace := inferInstance

/-- Record the values of a continuous path on rational times. -/
def rationalPathEvaluation {E : Type*} [TopologicalSpace E] (f : C(ℝ, E)) (q : ℚ) : E :=
  f (q : ℝ)

/-- Rational evaluations generate the Borel sigma-algebra of continuous paths. -/
theorem rationalPathEvaluation_measurableEmbedding {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    MeasurableEmbedding (rationalPathEvaluation : C(ℝ, E) → ℚ → E) := by
  have hMeas : Measurable (rationalPathEvaluation : C(ℝ, E) → ℚ → E) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval (q : ℝ)
  apply hMeas.measurableEmbedding
  intro f g h
  apply DFunLike.coe_injective
  exact Rat.denseRange_cast.equalizer f.continuous g.continuous (funext fun q => congrFun h q)

theorem continuousPath_borel_eq_rationalEvaluation {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    borel C(ℝ, E) = (inferInstance : MeasurableSpace (ℚ → E)).comap rationalPathEvaluation :=
  rationalPathEvaluation_measurableEmbedding.comap_eq.symm

/-- Choose a measurable compact-open version of a coordinate-measurable process
with almost-surely continuous paths. The equality holds on every time on one
event of full measure. -/
theorem exists_measurable_continuousPath_version {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
    [BorelSpace E] [Nonempty E] {μ : Measure Ω} {X : ℝ → Ω → E}
    (hX : ∀ t, Measurable (X t))
    (hC : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) :
    ∃ F : Ω → C(ℝ, E), Measurable F ∧ ∀ᵐ ω ∂μ, ∀ t, F ω t = X t ω := by
  obtain ⟨s, hsAE, hs, hGood⟩ := hC.exists_measurable_mem
  classical
  let c : E := Classical.choice inferInstance
  let F (ω : Ω) : C(ℝ, E) :=
    if hω : ω ∈ s then ⟨fun t => X t ω, hGood ω hω⟩ else ContinuousMap.const ℝ c
  refine ⟨F, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · have hEq : (fun ω => F ω t) = s.piecewise (X t) (fun _ => c) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [F, hω]
    rw [hEq]
    exact (hX t).piecewise hs measurable_const
  · filter_upwards [hsAE] with ω hω t
    simp [F, hω]

abbrev BrownianDriverPath := C(ℝ, ℝ × ℝ)

/-- A Brownian driver has a measurable continuous path observation. -/
theorem exists_brownianPathObservation {P : PhaseModel} (hP : IsBrownianNoise P) :
    ∃ B : P.Sample → BrownianDriverPath, Measurable B ∧
      ∀ᵐ ω ∂P.law, ∀ t, B ω t = P.noise t ω :=
  exists_measurable_continuousPath_version hP.1 (hP.2.1.mono fun _ h => h.1)

/-- The Brownian driver law is unique on the continuous path space. -/
theorem brownianPathObservation_law_eq {P Q : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law]
    (hP : IsBrownianNoise P) (hQ : IsBrownianNoise Q)
    {B : P.Sample → BrownianDriverPath} {D : Q.Sample → BrownianDriverPath}
    (hB : Measurable B) (hD : Measurable D)
    (hBAE : ∀ᵐ ω ∂P.law, ∀ t, B ω t = P.noise t ω)
    (hDAE : ∀ᵐ ω ∂Q.law, ∀ t, D ω t = Q.noise t ω) :
    P.law.map B = Q.law.map D := by
  let e : BrownianDriverPath → ℚ → ℝ × ℝ := rationalPathEvaluation
  have he : MeasurableEmbedding e := rationalPathEvaluation_measurableEmbedding
  apply he.map_injective
  rw [Measure.map_map he.measurable hB, Measure.map_map he.measurable hD]
  have hB' : e ∘ B =ᵐ[P.law] fun ω (q : ℚ) => P.noise (q : ℝ) ω := by
    filter_upwards [hBAE] with ω hω
    funext q
    exact hω (q : ℝ)
  have hD' : e ∘ D =ᵐ[Q.law] fun ω (q : ℚ) => Q.noise (q : ℝ) ω := by
    filter_upwards [hDAE] with ω hω
    funext q
    exact hω (q : ℝ)
  rw [Measure.map_congr hB', Measure.map_congr hD']
  exact brownianNoise_arrayLaw_eq hP hQ (fun q : ℚ => (q : ℝ))

/-- The time trajectory of a fixed spectral phase is a random continuous path. -/
theorem exists_spectralPhasePathObservation {P : PhaseModel} (hN : IsBrownianNoise P)
    {β δ : ℝ} (hP : SolvesPhaseSDE P β δ) (spectral : ℝ) :
    ∃ Φ : P.Sample → C(ℝ, ℝ), Measurable Φ ∧
      ∀ᵐ ω ∂P.law, ∀ t, Φ ω t = P.phase spectral t ω :=
  exists_measurable_continuousPath_version
    (fun t => ((hP spectral).1 t).mono (noisePast_le_space hN t) le_rfl)
    ((hP spectral).2.1.mono fun _ h => h.1)

/-- A countable set of spectral parameters has a simultaneous path version. -/
theorem exists_spectralPhasePathArray {ι : Type*} [Countable ι]
    {P : PhaseModel} (hN : IsBrownianNoise P) {β δ : ℝ} (hP : SolvesPhaseSDE P β δ)
    (spectral : ι → ℝ) :
    ∃ Φ : P.Sample → ι → C(ℝ, ℝ), Measurable Φ ∧
      ∀ᵐ ω ∂P.law, ∀ i t, Φ ω i t = P.phase (spectral i) t ω := by
  choose Φ hΦ hEq using fun i => exists_spectralPhasePathObservation hN hP (spectral i)
  exact ⟨fun ω i => Φ i ω, Measurable.of_eval hΦ, ae_all_iff.2 hEq⟩

end SineBetaMom

end
