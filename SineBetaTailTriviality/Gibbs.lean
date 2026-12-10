module

public import SineBetaTailTriviality.Tail
public import SineBetaDLR.ConfigurationLaws
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Corollary 1.2 allows any bounded Borel region, including null regions. -/
structure BoundedRegion where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  bounded : Bornology.IsBounded carrier

namespace BoundedRegion

noncomputable def exterior (W : BoundedRegion) (γ : Configuration) : Configuration :=
  γ.restrict W.carrierᶜ W.measurable.compl

end BoundedRegion

noncomputable def exteriorWeightCutoff (β : ℝ) (η : Configuration) (x : ℝ) (m : ℕ) : ℝ :=
  ∏ᶠ u : ℝ, if |u| ≤ (m : ℝ) then (|1 - x / u| ^ β) ^ η.count {u} else 1

noncomputable def labelledInteriorVolume (W : BoundedRegion) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict W.carrier)

noncomputable def labelledGibbsWeight {n : ℕ} (β : ℝ) (ω : ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ β else 1) *
      ∏ i : Fin n, ω (x i))

noncomputable def gibbsPartition (β : ℝ) (W : BoundedRegion) (n : ℕ) (ω : ℝ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x, labelledGibbsWeight β ω x ∂labelledInteriorVolume W n

noncomputable def goodExteriorLaw (β : ℝ) (W : BoundedRegion) (η : Configuration)
    (n : ℕ) (ω : ℝ → ℝ) : Measure Configuration :=
  ((gibbsPartition β W n ω)⁻¹ •
    (labelledInteriorVolume W n).withDensity (labelledGibbsWeight β ω)).map
      (fun x => η.add (Configuration.ofTuple x))

/-- One exterior-law version in v1 pp. 2–3, including the specified Dirac fallback. -/
def IsExteriorGibbsKernel (β : ℝ) (P : PointProcess) (W : BoundedRegion)
    (κ : Kernel Configuration Configuration) : Prop :=
  IsMarkovKernel κ ∧
    ∃ (N : Configuration → ℕ) (good : Set Configuration) (ω : Configuration → ℝ → ℝ),
      Measurable N ∧ MeasurableSet good ∧
      (∀ᵐ γ ∂(P : Measure Configuration), γ.count W.carrier = N (W.exterior γ)) ∧
      (∀ᵐ γ ∂(P : Measure Configuration), W.exterior γ ∈ good) ∧
      (∀ η ∈ good, η ∈ Configuration.Inside W.carrierᶜ ∧ η.measure {0} = 0 ∧
        Measurable (ω η) ∧
        (∀ᵐ x ∂(volume.restrict W.carrier),
          0 < ω η x ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω η x))) ∧
        0 < gibbsPartition β W (N η) (ω η) ∧
        gibbsPartition β W (N η) (ω η) < ⊤ ∧
        κ η = goodExteriorLaw β W η (N η) (ω η)) ∧
      (∀ η ∉ good, κ η = Measure.dirac η)

/-- Fixed once per beta and reference law. Its windows act by first restricting to the exterior. -/
structure PaperGibbsSpecification (β : ℝ) (P : PointProcess) where
  exteriorKernel : BoundedRegion → Kernel Configuration Configuration
  isExteriorGibbsKernel : ∀ W, IsExteriorGibbsKernel β P W (exteriorKernel W)

noncomputable def PaperGibbsSpecification.window {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion) : Kernel Configuration Configuration :=
  (Γ.exteriorKernel W).comap W.exterior (Configuration.measurable_restrict W.measurable.compl)

/-- The full class in v1 p. 3. The candidate ranges over all Borel probability laws. -/
def IsFixedKernelGibbs {β : ℝ} {P : PointProcess} (Γ : PaperGibbsSpecification β P)
    (ν : PointProcess) : Prop :=
  ∀ W : BoundedRegion, (ν : Measure Configuration).bind (Γ.window W) = ν

/-- Explicit extremality in the full convex class, v1 Corollary 1.2. -/
def IsExtremeFixedKernelGibbs {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (μ : PointProcess) : Prop :=
  IsFixedKernelGibbs Γ μ ∧
  ∀ (ν₁ ν₂ : PointProcess) (a : ℝ≥0), 0 < a → a < 1 →
    IsFixedKernelGibbs Γ ν₁ → IsFixedKernelGibbs Γ ν₂ →
    (μ : Measure Configuration) =
      a • (ν₁ : Measure Configuration) + (1 - a) • (ν₂ : Measure Configuration) →
    ν₁ = μ ∧ ν₂ = μ

end SineBetaTailTriviality

end
