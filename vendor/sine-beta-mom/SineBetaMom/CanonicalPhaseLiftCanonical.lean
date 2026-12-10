module

public import SineBetaMom.CanonicalPhaseLiftUnique
public import SineBetaMom.CanonicalPhaseAngleTime

@[expose] public section

noncomputable section

open scoped Topology
open unitInterval

namespace SineBetaMom

variable {A : Type*} [TopologicalSpace A]

theorem continuous_canonicalPhaseStructure : Continuous canonicalPhaseStructure := by
  have h : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) - Complex.I * (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  simpa only [← canonicalPhaseStructure_eq] using h

/-- The canonical complex coordinate `A-iB` as a jointly continuous family. -/
def canonicalPhaseStructureMap (P : C(A × I, ℝ × ℝ)) : C(A × I, ℂ) where
  toFun x := canonicalPhaseStructure (P x)
  continuous_toFun := continuous_canonicalPhaseStructure.comp P.continuous

/-- Normalized continuous phase for an everywhere nonzero canonical vector.
The initial vector lies on the positive horizontal ray. -/
def canonicalVectorPhaseLift (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) : C(A × I, ℝ) :=
  canonicalPhaseLift (canonicalPhaseStructureMap P)
    (fun x ↦ canonicalPhaseStructure_ne_zero (hne x))
    (fun a ↦ Complex.arg_eq_zero_iff.mpr ⟨hre a |>.le, by
      simp [canonicalPhaseStructureMap, canonicalPhaseStructure, him a]⟩)

@[simp] theorem canonicalVectorPhaseLift_zero (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) (a : A) :
    canonicalVectorPhaseLift P hne hre him (a, 0) = 0 := by
  exact canonicalPhaseLift_zero ..

theorem canonicalVectorPhaseLift_eq_principal_add_four_pi (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) (a : A) (t : I) :
    ∃ k : ℤ, canonicalVectorPhaseLift P hne hre him (a, t) =
      canonicalPhasePrincipalAngle (P (a, t)) + 4 * Real.pi * (k : ℝ) := by
  exact canonicalPhaseLift_eq_two_arg_add_four_pi ..

/-- The normalized global phase has precisely the local reversed canonical
noise and drift coefficients. This statement is algebraic; application of
Itô's formula to a stochastic canonical solution remains a separate step. -/
theorem canonicalVectorPhaseLift_coefficients (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) (β δ spectral u : ℝ) (a : A) (t : I) :
    let p := P (a, t)
    let φ := canonicalVectorPhaseLift P hne hre him (a, t)
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) = Real.cos φ - 1 ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) = Real.sin φ ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral u p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral u φ := by
  exact canonicalPhaseAngle_coefficients_of_lift β δ spectral u (hne (a, t))
    (canonicalVectorPhaseLift_eq_principal_add_four_pi P hne hre him a t)

end SineBetaMom

end
