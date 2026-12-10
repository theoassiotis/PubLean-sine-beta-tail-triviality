module

public import SineBetaMom.CanonicalPhaseAngleDifferential

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- The real-tilt canonical coefficients in Li--Valkó v1 (41). -/
noncomputable def canonicalPhaseReversedDrift (β δ spectral t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let k := spectral * (β / 8) * Real.exp (β * t / 4)
  (k * p.2, -δ * p.2 - k * p.1)

def canonicalPhaseReversedNoiseOne (p : ℝ × ℝ) : ℝ × ℝ := (-p.2,0)
def canonicalPhaseReversedNoiseTwo (p : ℝ × ℝ) : ℝ × ℝ := (0,p.2)

noncomputable def canonicalPhaseAngleHessianQuadratic (p v : ℝ × ℝ) : ℝ :=
  (canonicalPhaseAngleHessian p v).1 * v.1 + (canonicalPhaseAngleHessian p v).2 * v.2

noncomputable def canonicalPhaseAngleItoCorrection (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (canonicalPhaseAngleHessianQuadratic p (canonicalPhaseReversedNoiseOne p) +
    canonicalPhaseAngleHessianQuadratic p (canonicalPhaseReversedNoiseTwo p))

/-- Harmonicity of the angle makes the two independent Brownian Hessian
contractions cancel exactly. This is an algebraic coefficient identity. -/
theorem canonicalPhaseAngleItoCorrection_eq_zero (p : ℝ × ℝ) :
    canonicalPhaseAngleItoCorrection p = 0 := by
  simp [canonicalPhaseAngleItoCorrection, canonicalPhaseAngleHessianQuadratic,
    canonicalPhaseAngleHessian, canonicalPhaseReversedNoiseOne, canonicalPhaseReversedNoiseTwo]
  ring

theorem canonicalPhaseAngle_noise_one {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) =
      Real.cos (canonicalPhaseAngle p) - 1 := by
  rw [cos_canonicalPhaseAngle hA]
  have hR := (canonicalPhaseRadiusSq_pos_of_fst hA).ne'
  simp [canonicalPhaseAngleDifferential, canonicalPhaseAngleGradient, canonicalPhaseReversedNoiseOne]
  unfold canonicalPhaseRadiusSq at *
  field_simp [hR]
  ring

theorem canonicalPhaseAngle_noise_two {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) =
      Real.sin (canonicalPhaseAngle p) := by
  rw [sin_canonicalPhaseAngle hA]
  simp [canonicalPhaseAngleDifferential, canonicalPhaseAngleGradient, canonicalPhaseReversedNoiseTwo]
  ring

/-- Substitution into the reversed canonical drift gives exactly the
project's phase drift in logarithmic time. No stochastic calculus premise
or conclusion is asserted by this deterministic identity. -/
theorem canonicalPhaseAngle_drift (β δ spectral t : ℝ) {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    canonicalPhaseAngleDifferential p (canonicalPhaseReversedDrift β δ spectral t p) +
      canonicalPhaseAngleItoCorrection p = phaseDrift β δ spectral t (canonicalPhaseAngle p) := by
  rw [canonicalPhaseAngleItoCorrection_eq_zero, add_zero, phaseDrift, sin_canonicalPhaseAngle hA]
  have hR := (canonicalPhaseRadiusSq_pos_of_fst hA).ne'
  simp [canonicalPhaseAngleDifferential, canonicalPhaseAngleGradient, canonicalPhaseReversedDrift]
  unfold canonicalPhaseRadiusSq at *
  field_simp [hR]
  ring

/-- The phase's scalar quadratic variation coefficient is the expected
sum of the squares of the two noise coefficients. -/
theorem canonicalPhaseAngle_noise_sq_sum {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    (canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p)) ^ (2 : ℕ) +
      (canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p)) ^ (2 : ℕ) =
        2 * (1 - Real.cos (canonicalPhaseAngle p)) := by
  rw [canonicalPhaseAngle_noise_one hA, canonicalPhaseAngle_noise_two hA]
  nlinarith [Real.sin_sq_add_cos_sq (canonicalPhaseAngle p)]

end SineBetaMom

end
