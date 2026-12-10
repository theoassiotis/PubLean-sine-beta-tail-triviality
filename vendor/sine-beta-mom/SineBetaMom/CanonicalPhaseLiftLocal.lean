module

public import SineBetaMom.CanonicalPhaseLiftCanonical

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology
open unitInterval

namespace SineBetaMom

/-- Two continuous real half-angle lifts which agree at one point agree in
a neighborhood of that point. No local connectedness assumption is needed. -/
theorem canonicalPhase_eventuallyEq_of_half_coe_eq
    {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hx : f x = g x)
    (hcoe : ∀ᶠ y in 𝓝 x, ((f y / 2 : ℝ) : Real.Angle) =
      ((g y / 2 : ℝ) : Real.Angle)) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨U, hU, hxU, hInj⟩ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).isLocalHomeomorph.isLocallyInjective
      (f x / 2)
  have hfU : ∀ᶠ y in 𝓝 x, f y / 2 ∈ U := (hf.div_const 2) (hU.mem_nhds hxU)
  have hgU : ∀ᶠ y in 𝓝 x, g y / 2 ∈ U :=
    (hg.div_const 2) (hU.mem_nhds (by simpa only [← hx] using hxU))
  filter_upwards [hfU, hgU, hcoe] with y hyf hyg hye
  have h := hInj hyf hyg hye
  linarith

theorem canonicalPhase_half_coe_of_four_pi {φ θ : ℝ}
    (h : ∃ k : ℤ, φ = 2 * θ + 4 * Real.pi * (k : ℝ)) :
    ((φ / 2 : ℝ) : Real.Angle) = (θ : Real.Angle) := by
  obtain ⟨k, hk⟩ := h
  apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
  exact ⟨k, by linarith⟩

/-- A continuous lifted phase is locally one fixed integer translate of a
genuine C² chart in the canonical vector. In particular, the integer cannot
change while staying in a sufficiently small parameter/time neighborhood. -/
theorem exists_canonicalPhaseLift_localChart
    {X : Type*} [TopologicalSpace X] {P : X → ℝ × ℝ} {φ : X → ℝ} {x : X}
    (hP : ContinuousAt P x) (hφ : ContinuousAt φ x) (hne : P x ≠ 0)
    (hLift : ∀ y, ∃ k : ℤ, φ y =
      canonicalPhasePrincipalAngle (P y) + 4 * Real.pi * (k : ℝ)) :
    ∃ (U : Set (ℝ × ℝ)) (F : (ℝ × ℝ) → ℝ) (k : ℤ),
      IsOpen U ∧ P x ∈ U ∧
      (∀ q ∈ U, ContDiffAt ℝ 2 F q ∧
        HasFDerivAt F (canonicalPhaseAngleDifferential q) q ∧
        HasFDerivAt canonicalPhaseAngleGradient (canonicalPhaseAngleHessian q) q) ∧
      ∀ᶠ y in 𝓝 x, P y ∈ U ∧ φ y = F (P y) + 4 * Real.pi * (k : ℝ) := by
  obtain ⟨U, F, hU, hxU, hF⟩ := exists_canonicalPhaseAngle_localChart hne
  obtain ⟨kφ, hkφ⟩ := hLift x
  obtain ⟨kF, hkF⟩ := (hF (P x) hxU).2.2.2
  let k : ℤ := kφ - kF
  have hAt : φ x = F (P x) + 4 * Real.pi * (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith
  have hG : ContinuousAt (fun y ↦ F (P y) + 4 * Real.pi * (k : ℝ)) x :=
    (((hF (P x) hxU).1.continuousAt).comp hP).add continuousAt_const
  have hPU : ∀ᶠ y in 𝓝 x, P y ∈ U := hP (hU.mem_nhds hxU)
  have hCoe : ∀ᶠ y in 𝓝 x, ((φ y / 2 : ℝ) : Real.Angle) =
      (((F (P y) + 4 * Real.pi * (k : ℝ)) / 2 : ℝ) : Real.Angle) := by
    filter_upwards [hPU] with y hy
    have hφarg := canonicalPhase_half_coe_of_four_pi (hLift y)
    have hFarg : ∃ m : ℤ, F (P y) + 4 * Real.pi * (k : ℝ) =
        2 * Complex.arg (canonicalPhaseStructure (P y)) + 4 * Real.pi * (m : ℝ) := by
      obtain ⟨m, hm⟩ := (hF (P y) hy).2.2.2
      refine ⟨m + k, ?_⟩
      rw [hm]
      simp only [canonicalPhasePrincipalAngle, Int.cast_add]
      ring
    exact hφarg.trans (canonicalPhase_half_coe_of_four_pi hFarg).symm
  have heq := canonicalPhase_eventuallyEq_of_half_coe_eq hφ hG hAt hCoe
  refine ⟨U, F, k, hU, hxU, ?_, ?_⟩
  · intro q hq
    exact ⟨(hF q hq).1, (hF q hq).2.1, (hF q hq).2.2.1⟩
  · filter_upwards [hPU, heq] with y hy he
    exact ⟨hy, he⟩

theorem canonicalVectorPhaseLift_eventually_eq_localChart
    {A : Type*} [TopologicalSpace A] (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) (x : A × I) :
    ∃ (U : Set (ℝ × ℝ)) (F : (ℝ × ℝ) → ℝ) (k : ℤ),
      IsOpen U ∧ P x ∈ U ∧
      (∀ q ∈ U, ContDiffAt ℝ 2 F q ∧
        HasFDerivAt F (canonicalPhaseAngleDifferential q) q ∧
        HasFDerivAt canonicalPhaseAngleGradient (canonicalPhaseAngleHessian q) q) ∧
      ∀ᶠ y in 𝓝 x, P y ∈ U ∧
        canonicalVectorPhaseLift P hne hre him y = F (P y) + 4 * Real.pi * (k : ℝ) := by
  apply exists_canonicalPhaseLift_localChart P.continuous.continuousAt
    (canonicalVectorPhaseLift P hne hre him).continuous.continuousAt (hne x)
  intro y
  exact canonicalVectorPhaseLift_eq_principal_add_four_pi P hne hre him y.1 y.2

end SineBetaMom

end
