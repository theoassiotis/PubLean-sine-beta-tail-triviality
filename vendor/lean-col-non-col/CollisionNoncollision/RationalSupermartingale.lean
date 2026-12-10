module

public import CollisionNoncollision.DiscreteMaximal
public import Mathlib.Data.NNRat.Encodable

/-! Exact nonnegative-rational-time maximal bounds. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set
open scoped ENNReal NNRat
noncomputable section

theorem rational_supermartingale_maximal {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Measure Ω} [IsFiniteMeasure ν] {ℱ : Filtration ℚ≥0 m} {Y : ℚ≥0 → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) (hNonneg : ∀ t, 0 ≤ᵐ[ν] Y t)
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * ν {ω | ∃ t : ℚ≥0, a ≤ Y t ω} ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂ν) :=
  supermartingale_maximal_countable hY hNonneg ha

theorem rational_maximal_of_setIntegral_le {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Measure Ω} [IsFiniteMeasure ν] (ℱ : Filtration ℚ≥0 m) (Y : ℚ≥0 → Ω → ℝ)
    (hMeas : ∀ t, @Measurable Ω ℝ (ℱ t) _ (Y t))
    (hInt : ∀ t, Integrable (Y t) ν) (hNonneg : ∀ t, 0 ≤ᵐ[ν] Y t)
    (hSuper : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, Y t ω ∂ν) ≤ ∫ ω in A, Y s ω ∂ν)
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * ν {ω | ∃ t : ℚ≥0, a ≤ Y t ω} ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂ν) :=
  maximal_countable_of_setIntegral_le ℱ Y hMeas hInt hNonneg hSuper ha

end
end CollisionNoncollision
end
