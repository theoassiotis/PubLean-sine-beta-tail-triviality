module

public import SineBetaTailTriviality.Statements
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- On simple configurations this is the ordered second factorial measure. -/
noncomputable def meanSimpleOrderedPairs (P : PointProcess) : Measure (ℝ × ℝ) :=
  (P : Measure Configuration).bind (fun γ =>
    (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2})

/-- Equation (3) in the intensity-one normalization, with the required simple-law scope. -/
def BoundedTwoPointDensity (P : PointProcess) : Prop :=
  (∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) ∧
  ∃ (ρ : ℝ × ℝ → ℝ≥0∞) (M : ℝ≥0∞), Measurable ρ ∧ M < ⊤ ∧
    (∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ρ z ≤ M) ∧
    meanSimpleOrderedPairs P = (volume : Measure (ℝ × ℝ)).withDensity ρ

/-- The conditional law identity on every bounded Borel window, v1 pp. 2–3. -/
def HasExteriorDLR {β : ℝ} {P : PointProcess} (Γ : PaperGibbsSpecification β P) : Prop :=
  ∀ (W : BoundedRegion) (A B : Set Configuration), MeasurableSet A →
    @MeasurableSet Configuration (exteriorSigma W.carrier) B →
    (∫⁻ γ in B, Γ.window W γ A ∂(P : Measure Configuration)) =
      (P : Measure Configuration) (A ∩ B)

def HasPaperDisintegration (β : ℝ) (P : PointProcess) : Prop :=
  ∃ Γ : PaperGibbsSpecification β P, HasExteriorDLR Γ

/-- The overcrowding input actually consumed in v1 pp. 16–17. -/
def LocalCountExponentialMoment (P : PointProcess) : Prop :=
  ∀ W : BoundedRegion,
    (∫⁻ γ, (4 : ℝ≥0∞) ^ γ.count W.carrier ∂(P : Measure Configuration)) < ⊤

structure RationalInterval where
  lower : ℚ
  upper : ℚ
  ordered : lower < upper

def RationalInterval.carrier (I : RationalInterval) : Set ℝ :=
  Ico (I.lower : ℝ) (I.upper : ℝ)

noncomputable def countProduct {p : ℕ} (I : Fin p → RationalInterval)
    (γ : Configuration) : ℝ :=
  ∏ i, (γ.count (I i).carrier : ℝ)

/-- The Dumaz–Malvy cluster limit in the count form used by the second proof. -/
def CountClusterDecay (P : PointProcess) : Prop :=
  ∀ (p q : ℕ) (I : Fin p → RationalInterval) (J : Fin q → RationalInterval),
    Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
    Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
    Tendsto (fun t : ℝ => ∫ γ, countProduct I γ * countProduct J (translate (-t) γ)
      ∂(P : Measure Configuration)) atTop
      (𝓝 ((∫ γ, countProduct I γ ∂(P : Measure Configuration)) *
        ∫ γ, countProduct J γ ∂(P : Measure Configuration)))

/-- Assiotis–Suzuki, arXiv:2607.22333v1, Theorem 1.5, capacity part. -/
def SineCollisionCapacity : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), capacity (sineBetaLaw β hβ) collisionSet = 0 ↔ 1 ≤ β

end SineBetaTailTriviality

end
