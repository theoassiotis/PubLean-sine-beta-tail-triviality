module

public import SineBetaMom.Ensembles
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The shared noise, coupled phases and independent terminal angle in (5)–(7). -/
structure PhaseModel where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  noise : ℝ → Sample → ℝ × ℝ
  phase : ℝ → ℝ → Sample → ℝ
  terminal : Sample → ℝ

attribute [instance] PhaseModel.space

def noiseIncrement (P : PhaseModel) (a b : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  P.noise b ω - P.noise a ω

/-- For negative times use past increments. Brownian levels anchored at time
zero involve increments after a negative time and cannot define its past. -/
@[instance_reducible] def noisePast (P : PhaseModel) (t : ℝ) : MeasurableSpace P.Sample :=
  ⨆ a : ℝ, ⨆ b : ℝ, ⨆ _hab : a ≤ b, ⨆ _hbt : b ≤ t,
    MeasurableSpace.comap (noiseIncrement P a b) inferInstance

@[instance_reducible] def allNoise (P : PhaseModel) : MeasurableSpace P.Sample :=
  ⨆ t : ℝ, noisePast P t

def IsBrownianNoise (P : PhaseModel) : Prop :=
  (∀ t, Measurable (P.noise t)) ∧
  (∀ᵐ ω ∂P.law, Continuous (fun t => P.noise t ω) ∧ P.noise 0 ω = 0) ∧
  ∀ a b : ℝ, a ≤ b →
    let G := gaussianReal 0 (Real.toNNReal (b - a))
    Measure.map (noiseIncrement P a b) P.law = G.prod G ∧
      Indep (noisePast P a)
        (MeasurableSpace.comap (noiseIncrement P a b) inferInstance) P.law

noncomputable def terminalLaw (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))).withDensity fun u =>
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.Gamma (1 + δ) ^ (2 : ℕ) /
      Real.Gamma (1 + 2 * δ) * ‖1 - unitPoint u‖ ^ (2 * δ))

noncomputable def phaseDrift (β δ spectral t p : ℝ) : ℝ :=
  spectral * (β / 4) * Real.exp (β * t / 4) - δ * Real.sin p

/-- Uniform left-point sums for the two Itô integrals in (6). -/
noncomputable def phaseNoiseSum (P : PhaseModel) (spectral a b : ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  let t (i : ℕ) : ℝ := a + (i : ℝ) * ((b - a) / (n : ℝ))
  ∑ i ∈ Finset.range n,
    let p := P.phase spectral (t i) ω
    let Δ := noiseIncrement P (t i) (t (i + 1)) ω
    (Real.cos p - 1) * Δ.1 + Real.sin p * Δ.2

/-- Strong-solution contract. The integral equation uses the L² limit of the
left-point sums on each compact time interval. The integrands are bounded,
continuous adapted processes. Construction and uniqueness are proof obligations. -/
def SolvesPhaseSDE (P : PhaseModel) (β δ : ℝ) : Prop :=
  ∀ spectral : ℝ,
    (∀ t, @Measurable _ _ (noisePast P t) _ (P.phase spectral t)) ∧
    (∀ᵐ ω ∂P.law, Continuous (fun t => P.phase spectral t ω) ∧
      Tendsto (fun t => P.phase spectral t ω) atBot (𝓝 0)) ∧
    ∀ a b : ℝ, a ≤ b →
      Tendsto (fun n : ℕ =>
        ∫⁻ ω, ENNReal.ofReal
          ((P.phase spectral b ω - P.phase spectral a ω -
            (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) -
            phaseNoiseSum P spectral a b n ω) ^ (2 : ℕ)) ∂P.law)
        atTop (𝓝 0)

noncomputable def phasePoints (P : PhaseModel) (ω : P.Sample) : Set ℝ :=
  { spectral | ∃ j : ℤ, P.phase spectral 0 ω = P.terminal ω + (2 * Real.pi) * (j : ℝ) }

noncomputable def pointCount (P : PhaseModel) (A : Set ℝ) (ω : P.Sample) : ℝ≥0∞ :=
  (phasePoints P ω ∩ A).encard.toENNReal

/-- Use δ = 0 for Sineβ and δ > 0 for the Hua–Pickrell process. Continuous
terminal phases fix a version simultaneously in the spectral parameter. -/
def IsPhaseModel (P : PhaseModel) (β δ : ℝ) : Prop :=
  IsProbabilityMeasure P.law ∧ IsBrownianNoise P ∧ SolvesPhaseSDE P β δ ∧
  Measurable P.terminal ∧ Measure.map P.terminal P.law = terminalLaw δ ∧
  Indep (MeasurableSpace.comap P.terminal inferInstance) (allNoise P) P.law ∧
  (∀ A : Set ℝ, MeasurableSet A → Measurable (pointCount P A)) ∧
  (∀ᵐ ω ∂P.law, Continuous (fun spectral => P.phase spectral 0 ω) ∧
    ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite)

noncomputable def symmetricTruncation (points : Set ℝ) (R : ℝ) : Finset ℝ :=
  open Classical in
  if h : (points ∩ {x | |x| < R}).Finite then h.toFinset else ∅

noncomputable def truncatedZeta (P : PhaseModel) (ω : P.Sample) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ x ∈ symmetricTruncation (phasePoints P ω) R, (1 - z / (x : ℂ))

/-- Definition 1.6, with Proposition 2.8's compact-uniform convergence built
into the realization predicate. Joint measurability permits iterated integrals. -/
def IsZeta (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) : Prop :=
  Measurable (Function.uncurry ζ) ∧
  (∀ᵐ ω ∂P.law, 0 ∉ phasePoints P ω ∧ Differentiable ℂ (ζ ω) ∧
    TendstoLocallyUniformly (fun R : ℝ => truncatedZeta P ω R) (ζ ω) atTop)

noncomputable def zetaSpatialMass (P : PhaseModel) (s : ℝ) (ζ : P.Sample → ℂ → ℂ)
    (ω : P.Sample) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (‖ζ ω (x : ℂ)‖ ^ (2 * s))

noncomputable def zetaSpatialMoment (P : PhaseModel) (k s : ℝ)
    (ζ : P.Sample → ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, zetaSpatialMass P s ζ ω ^ (k - 1) ∂P.law

end SineBetaMom

end
