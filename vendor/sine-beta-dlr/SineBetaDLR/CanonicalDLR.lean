module

public import SineBetaDLR.Configuration
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

structure Window where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  bounded : Bornology.IsBounded carrier
  volume_pos : 0 < volume carrier

/-- The logarithmic kernel, with the diagonal value specified in Section 2. -/
def logKernel (z : ℝ) : ℝ := -Real.log |z|

def cutoff (p : ℕ) : Set ℝ := Icc (-(p : ℝ) / 2) ((p : ℝ) / 2)

def uniformOn (s : Set ℝ) : Measure ℝ :=
  (volume s)⁻¹ • volume.restrict s

def independentCoordinates (n : ℕ) (μ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => μ)

/-- This ambient measure is carried by the fixed-count fibre. -/
def binomial (Λ : Window) (n : ℕ) : Measure Configuration :=
  (independentCoordinates n (uniformOn Λ.carrier)).map Configuration.ofTuple

/-- Definition 2.1. For a simple configuration, the zero diagonal value removes
the atomic diagonal from the ordered double integral. -/
def interiorHamiltonian (Λ : Window) (η : Configuration) : EReal :=
  if η.Simple then
    ((1 / 2 : ℝ) * ∫ x, ∫ y, logKernel (x - y) ∂(η.measure.restrict Λ.carrier)
       ∂(η.measure.restrict Λ.carrier) : ℝ)
  else ⊤

/-- Definition 2.1. The two interior integrals implement the signed change
`η - γ|Λ` against the truncated exterior. -/
def truncatedMove (Λ : Window) (p : ℕ) (η γ : Configuration) : ℝ :=
  let ξ := γ.measure.restrict (cutoff p \ Λ.carrier)
  (∫ x, ∫ y, logKernel (x - y) ∂ξ ∂(η.measure.restrict Λ.carrier)) -
    (∫ x, ∫ y, logKernel (x - y) ∂ξ ∂(γ.measure.restrict Λ.carrier))

def IsMoveLimit (Λ : Window) (γ : Configuration) (M : Configuration → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
    1 ≤ p ∧ Λ.carrier ⊆ cutoff p ∧
      ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
        |truncatedMove Λ p η γ - M η| < ε

def gibbsWeight (β : ℝ) (Λ : Window) (M : Configuration → ℝ)
    (η : Configuration) : ℝ≥0∞ :=
  if interiorHamiltonian Λ η = ⊤ then 0
  else ENNReal.ofReal (Real.exp (-β * ((interiorHamiltonian Λ η).toReal + M η)))

def partition (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) : ℝ≥0∞ :=
  ∫⁻ η, gibbsWeight β Λ M η ∂binomial Λ (γ.count Λ.carrier)

def canonicalGibbs (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) : Measure Configuration :=
  (partition β Λ γ M)⁻¹ •
    (binomial Λ (γ.count Λ.carrier)).withDensity (gibbsWeight β Λ M)

@[instance_reducible]
def exteriorSigma (s : Set ℝ) : MeasurableSpace Configuration :=
  ⨆ (B : {B : Set ℝ // MeasurableSet B ∧ Bornology.IsBounded B ∧ B ⊆ sᶜ}),
    MeasurableSpace.comap (fun γ : Configuration => γ.measure B.val) inferInstance

@[instance_reducible]
def canonicalSigma (Λ : Window) : MeasurableSpace Configuration :=
  exteriorSigma Λ.carrier ⊔
    MeasurableSpace.comap (fun γ : Configuration => γ.measure Λ.carrier) inferInstance

theorem exteriorSigma_le (s : Set ℝ) :
    exteriorSigma s ≤ (inferInstance : MeasurableSpace Configuration) := by
  exact iSup_le (fun B => (Configuration.measurable_apply B.property.1).comap_le)

theorem canonicalSigma_le (Λ : Window) :
    canonicalSigma Λ ≤ (inferInstance : MeasurableSpace Configuration) :=
  sup_le (exteriorSigma_le Λ.carrier) (Configuration.measurable_apply Λ.measurable).comap_le

/-- Complete a conditioning sigma-field modulo null events of the ambient law. -/
@[instance_reducible]
def completedSigma (P : PointProcess) (m : MeasurableSpace Configuration)
    (_hm : m ≤ Configuration.instMeasurableSpace) : MeasurableSpace Configuration :=
  let μ := @ProbabilityMeasure.toMeasure Configuration Configuration.instMeasurableSpace P
  eventuallyMeasurableSpace m (ae μ)

def UniversallyMeasurable (A : Set Configuration) : Prop :=
  ∀ Q : PointProcess, NullMeasurableSet A (Q : Measure Configuration)

/-- Definition 2.2. The interior laws are represented on the ambient space,
with probability one on the subspace of configurations in `Λ`. -/
def CanonicalDLR (β : ℝ) (P : PointProcess) : Prop :=
  0 < β ∧ ∀ Λ : Window,
    ∃ (A : Set Configuration) (K : Configuration → Measure Configuration),
      UniversallyMeasurable A ∧ (∀ᵐ γ ∂(P : Measure Configuration), γ ∈ A) ∧
      (∀ γ, IsProbabilityMeasure (K γ) ∧ K γ (Configuration.Inside Λ.carrier)ᶜ = 0) ∧
      (∀ s : Set Configuration, MeasurableSet s →
        @Measurable Configuration ℝ≥0∞ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ))
          inferInstance (fun γ => K γ s)) ∧
      (∀ γ ∈ A, ∃ M : Configuration → ℝ,
        IsMoveLimit Λ γ M ∧ 0 < partition β Λ γ M ∧ partition β Λ γ M < ⊤ ∧
          K γ = canonicalGibbs β Λ γ M) ∧
      (∀ F : Configuration → ℝ, Measurable F → Bornology.IsBounded (range F) →
        (∫ γ, F γ ∂(P : Measure Configuration)) =
          ∫ γ, (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ)
            ∂(P : Measure Configuration))

end

end SineBetaDLR

end
