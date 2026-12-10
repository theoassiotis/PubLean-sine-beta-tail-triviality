module

public import SineBetaMom.CanonicalPhaseLift

@[expose] public section

noncomputable section

open scoped Topology
open unitInterval

namespace SineBetaMom

variable {A : Type*} [TopologicalSpace A]

/-- Uniqueness needs continuity only along each time fibre. In particular,
any pathwise construction with these normalizations agrees with the jointly
continuous covering lift. -/
theorem canonicalPhaseHalfLift_unique (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (G : I × A → ℝ) (hcont : ∀ a, Continuous (fun t ↦ G (t, a)))
    (harg : ∀ t a, (G (t, a) : Real.Angle) = (Complex.arg (E (a, t)) : Real.Angle))
    (hGzero : ∀ a, G (0, a) = 0) :
    G = canonicalPhaseHalfLift E hne hzero := by
  apply ((AddCircle.isCoveringMap_coe (2 * Real.pi)).eq_liftHomotopy_iff
    (H := canonicalPhaseCircleMap E hne) (f := .const A 0)
    (by
      intro a
      change (Complex.arg (E (a, 0)) : Real.Angle) = ((0 : ℝ) : Real.Angle)
      rw [hzero a]) G).mpr
  exact ⟨hcont, funext fun ⟨t, a⟩ ↦ harg t a, hGzero⟩

theorem canonicalPhaseLift_unique (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (F : A × I → ℝ) (hcont : ∀ a, Continuous (fun t ↦ F (a, t)))
    (harg : ∀ a t, ((F (a, t) / 2 : ℝ) : Real.Angle) =
      (Complex.arg (E (a, t)) : Real.Angle))
    (hFzero : ∀ a, F (a, 0) = 0) :
    F = canonicalPhaseLift E hne hzero := by
  have hhalf := canonicalPhaseHalfLift_unique E hne hzero
    (fun x ↦ F (x.2, x.1) / 2)
    (fun a ↦ (hcont a).div_const 2) (fun t a ↦ harg a t)
    (by intro a; simp [hFzero a])
  funext ⟨a, t⟩
  have h := congr_fun hhalf (t, a)
  change F (a, t) = 2 * canonicalPhaseHalfLift E hne hzero (t, a)
  dsimp only at h
  linarith

/-- An everywhere nonzero, jointly continuous complex family with positive
real initial boundary has a unique jointly continuous normalized twice-angle
lift. This is global in the parameter space, including `A = ℝ`. -/
theorem existsUnique_canonicalPhaseLift (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0)
    (hre : ∀ a, 0 < (E (a, 0)).re) (him : ∀ a, (E (a, 0)).im = 0) :
    ∃! F : C(A × I, ℝ), (∀ a, F (a, 0) = 0) ∧
      ∀ a t, ((F (a, t) / 2 : ℝ) : Real.Angle) =
        (Complex.arg (E (a, t)) : Real.Angle) := by
  have hzero : ∀ a, Complex.arg (E (a, 0)) = 0 := fun a ↦
    Complex.arg_eq_zero_iff.mpr ⟨(hre a).le, him a⟩
  refine ⟨canonicalPhaseLift E hne hzero, ?_, ?_⟩
  · exact ⟨canonicalPhaseLift_zero E hne hzero,
      canonicalPhaseLift_half_coe E hne hzero⟩
  · intro F hF
    apply DFunLike.coe_injective
    exact canonicalPhaseLift_unique E hne hzero F
      (fun a ↦ F.continuous.comp (continuous_const.prodMk continuous_id)) hF.2 hF.1

/-- The phase is unique even if its lifting property is supplied as an
explicit 4π-integer ambiguity instead of equality in `Real.Angle`. -/
theorem canonicalPhaseLift_unique_of_four_pi (E : C(A × I, ℂ))
    (hne : ∀ x, E x ≠ 0) (hzero : ∀ a, Complex.arg (E (a, 0)) = 0)
    (F : A × I → ℝ) (hcont : ∀ a, Continuous (fun t ↦ F (a, t)))
    (harg : ∀ a t, ∃ k : ℤ, F (a, t) =
      2 * Complex.arg (E (a, t)) + 4 * Real.pi * (k : ℝ))
    (hFzero : ∀ a, F (a, 0) = 0) :
    F = canonicalPhaseLift E hne hzero := by
  apply canonicalPhaseLift_unique E hne hzero F hcont ?_ hFzero
  intro a t
  obtain ⟨k, hk⟩ := harg a t
  apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
  refine ⟨k, ?_⟩
  linarith

end SineBetaMom

end
