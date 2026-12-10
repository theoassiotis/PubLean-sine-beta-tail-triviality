module

public import SineBetaMom.ReversedCanonicalMeasurabilitySpectral
public import SineBetaMom.CanonicalPhaseLiftCanonical

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set unitInterval
open scoped Topology

namespace SineBetaMom

/-- Continuous nonzero frame paths with the positive-real entrance
normalization. This universal path space carries its inherited Borel structure. -/
abbrev ReversedCanonicalMeasurabilityFrameSpace :=
  {P : C(I, ℝ × ℝ) // (∀ t, P t ≠ 0) ∧ 0 < (P 0).1 ∧ (P 0).2 = 0}

def reversedCanonicalMeasurabilityFrameEvaluation :
    C(ReversedCanonicalMeasurabilityFrameSpace × I, ℝ × ℝ) where
  toFun x := x.1.val x.2
  continuous_toFun := continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A single jointly continuous universal lift fixes the branch for every
admissible frame path; no topology on a random sample space is required. -/
def reversedCanonicalMeasurabilityUniversalPhase :
    C(ReversedCanonicalMeasurabilityFrameSpace × I, ℝ) :=
  canonicalVectorPhaseLift reversedCanonicalMeasurabilityFrameEvaluation
    (fun x ↦ x.1.property.1 x.2) (fun x ↦ x.property.2.1) (fun x ↦ x.property.2.2)

def reversedCanonicalMeasurabilityUniversalPhasePath
    (P : ReversedCanonicalMeasurabilityFrameSpace) : C(I, ℝ) where
  toFun t := reversedCanonicalMeasurabilityUniversalPhase (P, t)
  continuous_toFun := reversedCanonicalMeasurabilityUniversalPhase.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem measurable_reversedCanonicalMeasurabilityUniversalPhasePath :
    Measurable reversedCanonicalMeasurabilityUniversalPhasePath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (reversedCanonicalMeasurabilityUniversalPhase.continuous.comp
    (continuous_id.prodMk continuous_const)).measurable

variable {Ω : Type*} [MeasurableSpace Ω]

def reversedCanonicalMeasurabilityPhasePath (P : Ω → C(I, ℝ × ℝ))
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) (ω : Ω) : C(I, ℝ) :=
  reversedCanonicalMeasurabilityUniversalPhasePath
    ⟨P ω, hne ω, hre ω, him ω⟩

theorem measurable_reversedCanonicalMeasurabilityPhasePath
    (P : Ω → C(I, ℝ × ℝ)) (hPm : Measurable P)
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) :
    Measurable (reversedCanonicalMeasurabilityPhasePath P hne hre him) :=
  measurable_reversedCanonicalMeasurabilityUniversalPhasePath.comp
    (hPm.subtype_mk (h := fun ω ↦ ⟨hne ω, hre ω, him ω⟩))

@[simp] theorem reversedCanonicalMeasurabilityPhasePath_zero
    (P : Ω → C(I, ℝ × ℝ))
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) (ω : Ω) :
    reversedCanonicalMeasurabilityPhasePath P hne hre him ω 0 = 0 := by
  exact canonicalVectorPhaseLift_zero reversedCanonicalMeasurabilityFrameEvaluation
    (fun x ↦ x.1.property.1 x.2) (fun x ↦ x.property.2.1) (fun x ↦ x.property.2.2)
    ⟨P ω, hne ω, hre ω, him ω⟩

theorem reversedCanonicalMeasurabilityPhasePath_lifts
    (P : Ω → C(I, ℝ × ℝ))
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) (ω : Ω) (t : I) :
    ∃ k : ℤ, reversedCanonicalMeasurabilityPhasePath P hne hre him ω t =
      canonicalPhasePrincipalAngle (P ω t) + 4 * Real.pi * (k : ℝ) := by
  exact canonicalVectorPhaseLift_eq_principal_add_four_pi reversedCanonicalMeasurabilityFrameEvaluation
    (fun x ↦ x.1.property.1 x.2) (fun x ↦ x.property.2.1) (fun x ↦ x.property.2.2)
    ⟨P ω, hne ω, hre ω, him ω⟩ t

/-- Measurable frame paths produce measurable normalized lifted phase
paths, with the actual 4π logarithm ambiguity and zero entrance value. -/
theorem exists_measurable_reversedCanonicalPhasePath
    (P : Ω → C(I, ℝ × ℝ)) (hPm : Measurable P)
    (hne : ∀ ω t, P ω t ≠ 0) (hre : ∀ ω, 0 < (P ω 0).1)
    (him : ∀ ω, (P ω 0).2 = 0) :
    ∃ F : Ω → C(I, ℝ), Measurable F ∧ (∀ ω, F ω 0 = 0) ∧
      ∀ ω t, ∃ k : ℤ, F ω t =
        canonicalPhasePrincipalAngle (P ω t) + 4 * Real.pi * (k : ℝ) :=
  ⟨reversedCanonicalMeasurabilityPhasePath P hne hre him,
    measurable_reversedCanonicalMeasurabilityPhasePath P hPm hne hre him,
    reversedCanonicalMeasurabilityPhasePath_zero P hne hre him,
    reversedCanonicalMeasurabilityPhasePath_lifts P hne hre him⟩

end SineBetaMom

end
