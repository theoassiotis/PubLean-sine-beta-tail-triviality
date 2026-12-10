module

public import SineBetaDLR.MainStatement

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The intensity convention of Section 2.1. -/
def UnitIntensity (P : PointProcess) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B →
    (∫⁻ γ, γ.measure B ∂(P : Measure Configuration)) = volume B

/-- Proposition 2.7(a), including the completion and bounded Borel windows. -/
def NumberRigid (P : PointProcess) : Prop :=
  ∀ Λ : Set ℝ, MeasurableSet Λ → Bornology.IsBounded Λ →
    @Measurable Configuration ℕ (completedSigma P (exteriorSigma Λ) (exteriorSigma_le Λ))
       inferInstance (fun γ => γ.count Λ)

def countDiscrepancySecondMoment (P : PointProcess) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal (((γ.count (Icc a b) : ℝ) - (b - a)) ^ 2)
    ∂(P : Measure Configuration)

/-- The closed interval form of Proposition 2.7(b). Unit intensity makes the
choice of interval endpoints immaterial. -/
def LinearCountDiscrepancy (P : PointProcess) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ≤ b →
    countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * (b - a))

/-- Proposition 2.7(c), with the real length tending to infinity. -/
def SublinearCountDiscrepancy (P : PointProcess) : Prop :=
  Tendsto (fun L : ℝ => countDiscrepancySecondMoment P 0 L / ENNReal.ofReal L)
    atTop (𝓝 0)

end

end SineBetaDLR

end
