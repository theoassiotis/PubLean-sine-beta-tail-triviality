module

public import SineBetaDLR.CanonicalDLR
public import SineBetaDLR.ElectricEnergy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SineBetaDLR

noncomputable section

def labelledCircularWeight {N : ℕ} (β : ℝ) (θ : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin N, ∏ j : Fin N,
    if i < j then ‖Complex.exp (Complex.I * (θ i : ℂ)) -
      Complex.exp (Complex.I * (θ j : ℂ))‖ ^ β else 1)

def labelledCircularLaw (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  let μ := independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))
  (∫⁻ θ, labelledCircularWeight β θ ∂μ)⁻¹ • μ.withDensity (labelledCircularWeight β)

def circularConfigurationLaw (β : ℝ) (N : ℕ) : Measure Configuration :=
  (labelledCircularLaw β N).map (fun θ =>
    Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * θ i))

/-- Definition of the Sine-beta law in Section 1.1 via its circular weak limit. -/
def IsSineBeta (β : ℝ) (P : PointProcess) : Prop :=
  ∀ F : Configuration → ℝ,
    @Continuous Configuration ℝ Configuration.vagueTopology inferInstance F →
    Measurable F → Bornology.IsBounded (range F) →
    Tendsto (fun N : ℕ => ∫ γ, F γ ∂circularConfigurationLaw β N) atTop
      (𝓝 (∫ γ, F γ ∂(P : Measure Configuration)))

def IsSolution (q β : ℝ) (P : PointProcess) : Prop :=
  IsStationary P ∧ processEnergy q P < ⊤ ∧ CanonicalDLR β P

/-- Proposition asserted by Theorem 1.1. The Sine-beta law is identified
by the weak-limit construction, and is the unique member of the DLR class. -/
def theorem_1_1 : Prop :=
  ∀ (q β : ℝ), 1 < q → q < 2 → 0 < β →
    ∃ S : PointProcess, IsSineBeta β S ∧ ∀ P : PointProcess, IsSolution q β P ↔ P = S

/-- The existence obligation in Theorem 1.1. -/
def theorem_1_1_existence : Prop :=
  ∀ (q β : ℝ), 1 < q → q < 2 → 0 < β →
    ∃ S : PointProcess, IsSineBeta β S ∧ IsSolution q β S

/-- The identification obligation in Theorem 1.1. -/
def theorem_1_1_uniqueness : Prop :=
  ∀ (q β : ℝ), 1 < q → q < 2 → 0 < β →
    ∀ S P : PointProcess, IsSineBeta β S → IsSolution q β P → P = S

end

end SineBetaDLR

end
