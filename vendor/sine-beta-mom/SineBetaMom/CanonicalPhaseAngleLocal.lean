module

public import SineBetaMom.CanonicalPhaseAngleGenerator

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Every nonzero canonical vector admits a genuine smooth branch of
`2 arg(A-iB)`: the lift differs from the principal twice-argument by a
multiple of 4π, as required for twice a complex logarithm. All branches
have the same checked first and second differential. -/
theorem exists_canonicalPhaseAngle_localChart {p : ℝ × ℝ} (hp : p ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (F : (ℝ × ℝ) → ℝ), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ContDiffAt ℝ 2 F q ∧
        HasFDerivAt F (canonicalPhaseAngleDifferential q) q ∧
        HasFDerivAt canonicalPhaseAngleGradient (canonicalPhaseAngleHessian q) q ∧
        ∃ k : ℤ, F q = canonicalPhasePrincipalAngle q + 4 * Real.pi * (k : ℝ) := by
  rcases lt_trichotomy p.1 0 with hA | hA | hA
  · refine ⟨{q | q.1 < 0}, canonicalPhaseAngleLeft,
      isOpen_lt continuous_fst continuous_const, hA, ?_⟩
    intro q hq
    have hq' : q.1 ≠ 0 := ne_of_lt hq
    refine ⟨contDiffAt_canonicalPhaseAngleLeft hq', hasFDerivAt_canonicalPhaseAngleLeft hq',
      hasFDerivAt_canonicalPhaseAngleGradient (canonicalPhaseRadiusSq_pos_of_fst hq').ne', ?_⟩
    by_cases hB : q.2 ≤ 0
    · refine ⟨0, ?_⟩
      simpa [canonicalPhasePrincipalAngle] using canonicalPhaseAngleLeft_eq_two_arg hq hB
    · refine ⟨1, ?_⟩
      simpa [canonicalPhasePrincipalAngle] using
        canonicalPhaseAngleLeft_eq_two_arg_add_four_pi hq (lt_of_not_ge hB)
  · have hB : p.2 ≠ 0 := by
      intro hB
      exact hp (Prod.ext hA hB)
    rcases lt_or_gt_of_ne hB with hB | hB
    · refine ⟨{q | q.2 < 0}, canonicalPhaseAngleVerticalUpper,
        isOpen_lt continuous_snd continuous_const, hB, ?_⟩
      intro q hq
      have hq' : q.2 ≠ 0 := ne_of_lt hq
      refine ⟨contDiffAt_canonicalPhaseAngleVerticalUpper hq', hasFDerivAt_canonicalPhaseAngleVerticalUpper hq',
        hasFDerivAt_canonicalPhaseAngleGradient (canonicalPhaseRadiusSq_pos_of_snd hq').ne', 0, ?_⟩
      simpa [canonicalPhasePrincipalAngle] using canonicalPhaseAngleVerticalUpper_eq_two_arg hq
    · refine ⟨{q | 0 < q.2}, canonicalPhaseAngleVertical,
        isOpen_lt continuous_const continuous_snd, hB, ?_⟩
      intro q hq
      have hq' : q.2 ≠ 0 := ne_of_gt hq
      refine ⟨contDiffAt_canonicalPhaseAngleVertical hq', hasFDerivAt_canonicalPhaseAngleVertical hq',
        hasFDerivAt_canonicalPhaseAngleGradient (canonicalPhaseRadiusSq_pos_of_snd hq').ne', 0, ?_⟩
      simpa [canonicalPhasePrincipalAngle] using canonicalPhaseAngleVertical_eq_two_arg hq
  · refine ⟨{q | 0 < q.1}, canonicalPhaseAngle,
      isOpen_lt continuous_const continuous_fst, hA, ?_⟩
    intro q hq
    have hq' : q.1 ≠ 0 := ne_of_gt hq
    refine ⟨contDiffAt_canonicalPhaseAngle hq', hasFDerivAt_canonicalPhaseAngle hq',
      hasFDerivAt_canonicalPhaseAngleGradient (canonicalPhaseRadiusSq_pos_of_fst hq').ne', 0, ?_⟩
    simpa [canonicalPhasePrincipalAngle] using canonicalPhaseAngle_eq_two_arg hq

/-- Coefficient identities are unchanged by the legitimate 4π changes of
local logarithm branch. -/
theorem canonicalPhaseAngle_coefficients_of_lift (β δ spectral t : ℝ)
    {p : ℝ × ℝ} (hp : p ≠ 0) {φ : ℝ}
    (hLift : ∃ k : ℤ, φ = canonicalPhasePrincipalAngle p + 4 * Real.pi * (k : ℝ)) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) = Real.cos φ - 1 ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) = Real.sin φ ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral t p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral t φ := by
  obtain ⟨k,rfl⟩ := hLift
  have hShift : 4 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hShift,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  simpa only [phaseDrift,Real.sin_add_int_mul_two_pi] using canonicalPhasePrincipalAngle_coefficients β δ spectral t hp

end SineBetaMom

end
