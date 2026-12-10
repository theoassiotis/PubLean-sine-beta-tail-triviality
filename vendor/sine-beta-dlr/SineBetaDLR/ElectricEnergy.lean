module

public import SineBetaDLR.Configuration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def onAxis (x : ℝ) : Plane := WithLp.toLp 2 ![x, 0]

/-- Representatives of the space in Definition 2.5, with the local condition
on every ball. The weak pairings and strip energies are invariant under a.e. equality. -/
def LocallyLq (q : ℝ) (E : Plane → Plane) : Prop :=
  ∀ r : ℝ, 0 < r →
    MemLp E (ENNReal.ofReal q) (volume.restrict (Metric.closedBall 0 r))

def DivergenceCompatible (γ : Configuration) (E : Plane → Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∫ X, fderiv ℝ φ X (E X)) =
      2 * Real.pi * ((∫ x, φ (onAxis x) ∂γ.measure) - ∫ x, φ (onAxis x))

def truncationPotential (ε : ℝ) (X : Plane) : ℝ :=
  if X = 0 then 0 else max (Real.log (ε / ‖X‖)) 0

/-- The a.e. weak gradient of `truncationPotential` for `0 < ε < 1`. -/
def truncationGradient (ε : ℝ) (X : Plane) : Plane :=
  if ‖X‖ < ε then -(‖X‖ ^ 2)⁻¹ • X else 0

def truncatedField (γ : Configuration) (E : Plane → Plane) (ε : ℝ)
    (X : Plane) : Plane :=
  E X - ∫ x, truncationGradient ε (X - onAxis x) ∂γ.measure

def strip (R : ℝ) : Set Plane :=
  {X | X 0 ∈ Icc (-R) R}

def stripEnergy (γ : Configuration) (E : Plane → Plane) (ε R : ℝ) : EReal :=
  ((ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹) *
    ∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)) : ℝ≥0∞) +
     (Real.log ε : EReal)

def cutoffEnergy (γ : Configuration) (E : Plane → Plane) (ε : ℝ) : EReal :=
  Filter.limsup (stripEnergy γ E ε) atTop

def IsFieldEnergy (γ : Configuration) (E : Plane → Plane) (e : EReal) : Prop :=
  Tendsto (cutoffEnergy γ E) (𝓝[>] (0 : ℝ)) (𝓝 e)

/-- Definition 2.6. The set of limiting values uses the one-sided cutoff limit,
then the infimum ranges over all divergence-compatible fields. -/
def pointEnergy (q : ℝ) (γ : Configuration) : EReal :=
  sInf {e : EReal | ∃ E : Plane → Plane,
    LocallyLq q E ∧ DivergenceCompatible γ E ∧ IsFieldEnergy γ E e}

def processEnergy (q : ℝ) (P : PointProcess) : EReal :=
  ((∫⁻ γ, (pointEnergy q γ).toENNReal ∂(P : Measure Configuration)) : EReal) -
    ((∫⁻ γ, (-pointEnergy q γ).toENNReal ∂(P : Measure Configuration)) : EReal)

end

end SineBetaDLR

end
