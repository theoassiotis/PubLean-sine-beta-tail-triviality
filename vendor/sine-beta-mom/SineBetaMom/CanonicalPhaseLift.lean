module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open scoped Topology
open unitInterval

namespace SineBetaMom

variable {A : Type*} [TopologicalSpace A]

/-- The circle-valued argument remains jointly continuous across the principal
argument cut. The interval coordinate comes first for homotopy lifting. -/
def canonicalPhaseCircleMap (E : C(A × I, ℂ)) (hne : ∀ x, E x ≠ 0) :
    C(I × A, Real.Angle) where
  toFun x := (Complex.arg (E (x.2, x.1)) : Real.Angle)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hE : ContinuousAt (fun y : I × A ↦ E (y.2, y.1)) x :=
      (E.continuous.comp continuous_swap).continuousAt
    have h := ContinuousAt.comp (f := fun y : I × A ↦ E (y.2, y.1)) (x := x)
      (Complex.continuousAt_arg_coe_angle (hne (x.2, x.1))) hE
    exact h

/-- The unique real argument starting at zero, before doubling. This uses
homotopy lifting, so the parameter space itself need not be simply connected. -/
def canonicalPhaseHalfLift (E : C(A × I, ℂ)) (hne : ∀ x, E x ≠ 0)
    (hzero : ∀ a, Complex.arg (E (a, 0)) = 0) : C(I × A, ℝ) :=
  (AddCircle.isCoveringMap_coe (2 * Real.pi)).liftHomotopy
    (canonicalPhaseCircleMap E hne) (.const A 0) (by
      intro a
      change (Complex.arg (E (a, 0)) : Real.Angle) = ((0 : ℝ) : Real.Angle)
      rw [hzero a])

/-- Joint continuous lift of twice the argument, normalized to zero at time
zero. Its ambiguity relative to the principal twice-argument is a multiple of
4π, rather than merely a multiple of 2π. -/
def canonicalPhaseLift (E : C(A × I, ℂ)) (hne : ∀ x, E x ≠ 0)
    (hzero : ∀ a, Complex.arg (E (a, 0)) = 0) : C(A × I, ℝ) where
  toFun x := 2 * canonicalPhaseHalfLift E hne hzero (x.2, x.1)
  continuous_toFun := continuous_const.mul
    ((canonicalPhaseHalfLift E hne hzero).continuous.comp continuous_swap)

@[simp] theorem canonicalPhaseHalfLift_zero (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0) (a : A) :
    canonicalPhaseHalfLift E hne hzero (0, a) = 0 := by
  exact (AddCircle.isCoveringMap_coe (2 * Real.pi)).liftHomotopy_zero
    (canonicalPhaseCircleMap E hne) (.const A 0) _ a

@[simp] theorem canonicalPhaseLift_zero (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0) (a : A) :
    canonicalPhaseLift E hne hzero (a, 0) = 0 := by
  simp [canonicalPhaseLift]

theorem canonicalPhaseHalfLift_coe (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (a : A) (t : I) :
    (canonicalPhaseHalfLift E hne hzero (t, a) : Real.Angle) =
      (Complex.arg (E (a, t)) : Real.Angle) := by
  exact congr_fun ((AddCircle.isCoveringMap_coe (2 * Real.pi)).liftHomotopy_lifts
    (canonicalPhaseCircleMap E hne) (.const A 0) _) (t, a)

theorem canonicalPhaseLift_half_coe (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (a : A) (t : I) :
    ((canonicalPhaseLift E hne hzero (a, t) / 2 : ℝ) : Real.Angle) =
      (Complex.arg (E (a, t)) : Real.Angle) := by
  simpa [canonicalPhaseLift] using canonicalPhaseHalfLift_coe E hne hzero a t

theorem canonicalPhaseLift_eq_two_arg_add_four_pi (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (a : A) (t : I) :
    ∃ k : ℤ, canonicalPhaseLift E hne hzero (a, t) =
      2 * Complex.arg (E (a, t)) + 4 * Real.pi * (k : ℝ) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (canonicalPhaseHalfLift_coe E hne hzero a t)
  refine ⟨k, ?_⟩
  change 2 * canonicalPhaseHalfLift E hne hzero (t, a) = _
  linarith

end SineBetaMom

end
