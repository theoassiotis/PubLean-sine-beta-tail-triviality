module

public import SineBetaTailTriviality.Dirichlet
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable local instance : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The ambient continuous configuration paths, including paths through collisions. -/
def ConfigurationPath := C(ℝ≥0, Configuration)

noncomputable instance : MeasurableSpace ConfigurationPath :=
  borel C(ℝ≥0, Configuration)

def ConfigurationPath.at (w : ConfigurationPath) (t : ℝ≥0) : Configuration :=
  (show C(ℝ≥0, Configuration) from w) t

@[instance_reducible]
def pastSigma (t : ℝ≥0) : MeasurableSpace ConfigurationPath :=
  ⨆ s : Set.Iic t, MeasurableSpace.comap
    (fun w : ConfigurationPath => w.at s.val) Configuration.instMeasurableSpace

def IsBoundedStoppingTime (σ : ConfigurationPath → ℝ≥0) : Prop :=
  (∃ M : ℝ≥0, ∀ w, σ w ≤ M) ∧
    ∀ t, @MeasurableSet ConfigurationPath (pastSigma t) {w | σ w ≤ t}

def IsMeasurableAtStoppingTime (σ : ConfigurationPath → ℝ≥0)
    (H : ConfigurationPath → ℝ) : Prop :=
  ∀ t (B : Set ℝ), MeasurableSet B →
    @MeasurableSet ConfigurationPath (pastSigma t) ({w | σ w ≤ t} ∩ H ⁻¹' B)

/-- Proper association with the form semigroup, with laws totalized on an exceptional set. -/
structure PaperDiffusion (P : PointProcess) extends PaperSemigroup P where
  law : Kernel Configuration ConfigurationPath
  probability : IsMarkovKernel law
  exceptional : Set Configuration
  exceptional_measurable : MeasurableSet exceptional
  exceptional_capacity : capacity P exceptional = 0
  starts : ∀ γ ∉ exceptional, ∀ᵐ w ∂law γ, w.at 0 = γ
  stays : ∀ γ ∉ exceptional, ∀ᵐ w ∂law γ, ∀ t, w.at t ∉ exceptional
  representsSemigroup : ∀ t (g : Configuration → ℝ) (hg : MemLp g 2 (P : Measure Configuration)),
    Measurable g → Bornology.IsBounded (range g) →
    (fun γ => ∫ w, g (w.at t) ∂law γ) =ᵐ[(P : Measure Configuration)] apply t (hg.toLp g)
  quasiContinuousTransition : ∀ t : ℝ≥0, 0 < t → ∀ g : Configuration → ℝ,
    Measurable g → Bornology.IsBounded (range g) →
    QuasiContinuous P (fun γ => ∫ w, g (w.at t) ∂law γ)
  strongMarkov : ∀ γ ∉ exceptional, ∀ (σ : ConfigurationPath → ℝ≥0),
    IsBoundedStoppingTime σ → ∀ (t : ℝ≥0) (H : ConfigurationPath → ℝ)
      (g : Configuration → ℝ),
    IsMeasurableAtStoppingTime σ H → Bornology.IsBounded (range H) →
    Measurable g → Bornology.IsBounded (range g) →
    (∫ w, H w * g (w.at (σ w + t)) ∂law γ) =
      ∫ w, H w * (∫ v, g (v.at t) ∂law (w.at (σ w))) ∂law γ

/-- v1 p. 5. Multiplicity at a single site defines the collision set. -/
def collisionSet : Set Configuration :=
  {γ | ∃ x : ℝ, 2 ≤ γ.measure {x}}

/-- Infimum over nonnegative hitting times, with infimum of the empty set equal to infinity. -/
noncomputable def collisionTime (w : ConfigurationPath) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // w.at t ∈ collisionSet}, (t.val : ℝ≥0∞)

end SineBetaTailTriviality

end
