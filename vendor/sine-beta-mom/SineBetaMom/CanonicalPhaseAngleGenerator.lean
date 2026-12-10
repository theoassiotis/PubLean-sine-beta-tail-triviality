module

public import SineBetaMom.CanonicalPhaseAngleCharts
public import SineBetaMom.CanonicalPhaseAngleCoefficients

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

noncomputable def canonicalPhasePrincipalAngle (p : ℝ × ℝ) : ℝ :=
  2 * Complex.arg (canonicalPhaseStructure p)

theorem canonicalPhaseStructure_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : canonicalPhaseStructure p ≠ 0 := by
  intro h
  have hA : p.1 = 0 := by simpa [canonicalPhaseStructure] using congrArg Complex.re h
  have hB : -p.2 = 0 := by simpa [canonicalPhaseStructure] using congrArg Complex.im h
  exact hp (Prod.ext hA (neg_eq_zero.mp hB))

theorem canonicalPhaseStructure_norm_sq (p : ℝ × ℝ) :
    ‖canonicalPhaseStructure p‖ ^ (2 : ℕ) = canonicalPhaseRadiusSq p := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [canonicalPhaseStructure,canonicalPhaseRadiusSq,Complex.normSq_apply]
  ring

theorem sin_canonicalPhasePrincipalAngle {p : ℝ × ℝ} (hp : p ≠ 0) :
    Real.sin (canonicalPhasePrincipalAngle p) = -2 * p.1 * p.2 / canonicalPhaseRadiusSq p := by
  unfold canonicalPhasePrincipalAngle
  rw [Real.sin_two_mul,Complex.sin_arg,Complex.cos_arg (canonicalPhaseStructure_ne_zero hp)]
  have hN := (norm_pos_iff.mpr (canonicalPhaseStructure_ne_zero hp)).ne'
  have hR := (canonicalPhaseRadiusSq_pos hp).ne'
  change 2 * ((-p.2) / ‖canonicalPhaseStructure p‖) * (p.1 / ‖canonicalPhaseStructure p‖) = _
  field_simp [hN,hR]
  rw [canonicalPhaseStructure_norm_sq]
  ring

theorem cos_canonicalPhasePrincipalAngle {p : ℝ × ℝ} (hp : p ≠ 0) :
    Real.cos (canonicalPhasePrincipalAngle p) =
      (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p := by
  unfold canonicalPhasePrincipalAngle
  rw [Real.cos_two_mul,Complex.cos_arg (canonicalPhaseStructure_ne_zero hp),div_pow,canonicalPhaseStructure_norm_sq]
  change 2 * (p.1 ^ (2 : ℕ) / canonicalPhaseRadiusSq p) - 1 = _
  have hR := (canonicalPhaseRadiusSq_pos hp).ne'
  unfold canonicalPhaseRadiusSq at *
  field_simp [hR]
  ring

/-- A branch-independent deterministic generator identity. Any local lift
with these sine/cosine coordinates has exactly the required phase
coefficients after substituting the reversed canonical drift and noise. -/
theorem canonicalPhaseAngle_coefficients_of_trig (β δ spectral t : ℝ)
    {p : ℝ × ℝ} (hR : canonicalPhaseRadiusSq p ≠ 0) {φ : ℝ}
    (hSin : Real.sin φ = -2 * p.1 * p.2 / canonicalPhaseRadiusSq p)
    (hCos : Real.cos φ = (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) = Real.cos φ - 1 ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) = Real.sin φ ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral t p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral t φ := by
  constructor
  · rw [hCos]
    simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,canonicalPhaseReversedNoiseOne]
    unfold canonicalPhaseRadiusSq at *
    field_simp [hR]
    ring
  constructor
  · rw [hSin]
    simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,canonicalPhaseReversedNoiseTwo]
    ring
  · rw [canonicalPhaseAngleItoCorrection_eq_zero,add_zero,phaseDrift,hSin]
    simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,canonicalPhaseReversedDrift]
    unfold canonicalPhaseRadiusSq at *
    field_simp [hR]
    ring

/-- At every nonzero canonical vector, the exact phase coefficients agree
with equation (80), represented by the principal twice-argument. Smooth
local charts are supplied separately; this is an algebraic substitution. -/
theorem canonicalPhasePrincipalAngle_coefficients (β δ spectral t : ℝ)
    {p : ℝ × ℝ} (hp : p ≠ 0) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) =
        Real.cos (canonicalPhasePrincipalAngle p) - 1 ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) =
        Real.sin (canonicalPhasePrincipalAngle p) ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral t p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral t (canonicalPhasePrincipalAngle p) :=
  canonicalPhaseAngle_coefficients_of_trig β δ spectral t (canonicalPhaseRadiusSq_pos hp).ne'
    (sin_canonicalPhasePrincipalAngle hp) (cos_canonicalPhasePrincipalAngle hp)

theorem canonicalPhaseAngleVertical_coefficients (β δ spectral t : ℝ)
    {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) =
        Real.cos (canonicalPhaseAngleVertical p) - 1 ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) =
        Real.sin (canonicalPhaseAngleVertical p) ∧
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral t p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral t (canonicalPhaseAngleVertical p) :=
  canonicalPhaseAngle_coefficients_of_trig β δ spectral t (canonicalPhaseRadiusSq_pos_of_snd hB).ne'
    (sin_canonicalPhaseAngleVertical hB) (cos_canonicalPhaseAngleVertical hB)

end SineBetaMom

end
