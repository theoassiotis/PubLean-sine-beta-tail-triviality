module

public import SineBetaMom.ReversedCanonicalMeasurabilityPhase
public import SineBetaMom.CanonicalPhaseLiftLocal

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set unitInterval
open scoped Topology

namespace SineBetaMom

theorem reversedCanonicalMeasurability_phasePath_unique (f g : C(I, ℝ))
    (hzero : f 0 = g 0)
    (hcoe : ∀ t, ((f t / 2 : ℝ) : Real.Angle) = ((g t / 2 : ℝ) : Real.Angle)) :
    f = g := by
  have h := (AddCircle.isCoveringMap_coe (2 * Real.pi)).eq_of_comp_eq
    (f.continuous.div_const 2) (g.continuous.div_const 2)
    (funext hcoe) 0 (congrArg (fun x : ℝ ↦ x / 2) hzero)
  apply ContinuousMap.ext
  intro t
  have ht := congr_fun h t
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem reversedCanonicalMeasurabilityPhasePath_unique
    (P : Ω → C(I, ℝ × ℝ))
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) (F : Ω → C(I, ℝ))
    (hFzero : ∀ ω, F ω 0 = 0)
    (hFlift : ∀ ω t, ∃ k : ℤ, F ω t =
      canonicalPhasePrincipalAngle (P ω t) + 4 * Real.pi * (k : ℝ)) :
    F = reversedCanonicalMeasurabilityPhasePath P hne hre him := by
  funext ω
  apply reversedCanonicalMeasurability_phasePath_unique
  · rw [hFzero ω, reversedCanonicalMeasurabilityPhasePath_zero]
  · intro t
    exact (canonicalPhase_half_coe_of_four_pi (hFlift ω t)).trans
      (canonicalPhase_half_coe_of_four_pi
        (reversedCanonicalMeasurabilityPhasePath_lifts P hne hre him ω t)).symm

/-- Any already constructed normalized continuous phase family is
measurable once its frame family is measurable. Uniqueness transports the
universal measurable lift to the exact phase used by the application. -/
theorem measurable_reversedCanonicalPhasePath_of_lift
    (P : Ω → C(I, ℝ × ℝ)) (hPm : Measurable P)
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) (F : Ω → C(I, ℝ))
    (hFzero : ∀ ω, F ω 0 = 0)
    (hFlift : ∀ ω t, ∃ k : ℤ, F ω t =
      canonicalPhasePrincipalAngle (P ω t) + 4 * Real.pi * (k : ℝ)) :
    Measurable F := by
  rw [reversedCanonicalMeasurabilityPhasePath_unique P hne hre him F hFzero hFlift]
  exact measurable_reversedCanonicalMeasurabilityPhasePath P hPm hne hre him

end SineBetaMom

end
