module

public import SineBetaMom.CanonicalPhaseAngleLocal
public import SineBetaMom.PhaseNormalization

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Li--Valkó's physical-to-logarithmic time u(t)=4 log(t)/β. -/
noncomputable def canonicalPhaseLogTime (β s : ℝ) : ℝ := (4 / β) * Real.log s

noncomputable def canonicalPhaseTimeSpeed (β s : ℝ) : ℝ := 4 / (β * s)

theorem hasDerivAt_canonicalPhaseLogTime (β : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (canonicalPhaseLogTime β) (canonicalPhaseTimeSpeed β s) s := by
  change HasDerivAt (fun y : ℝ => (4 / β) * Real.log y) (4 / (β * s)) s
  convert (Real.hasDerivAt_log hs.ne').const_mul (4 / β) using 1 <;>
    simp [div_eq_mul_inv] <;> ring

theorem canonicalPhaseLogTime_exp_inverse {β s : ℝ} (hβ : β ≠ 0) (hs : 0 < s) :
    Real.exp (β * canonicalPhaseLogTime β s / 4) = s := by
  have hExp : β * canonicalPhaseLogTime β s / 4 = Real.log s := by
    unfold canonicalPhaseLogTime
    field_simp
  rw [hExp,Real.exp_log hs]

theorem canonicalPhaseAngle_physical_drift {β s : ℝ} (hβ : β ≠ 0) (hs : 0 < s)
    (δ spectral φ : ℝ) :
    canonicalPhaseTimeSpeed β s * phaseDrift β δ spectral (canonicalPhaseLogTime β s) φ =
      spectral - δ * canonicalPhaseTimeSpeed β s * Real.sin φ := by
  rw [phaseDrift,canonicalPhaseLogTime_exp_inverse hβ hs]
  unfold canonicalPhaseTimeSpeed
  field_simp

theorem canonicalPhaseTimeSpeed_sqrt (β s : ℝ) :
    Real.sqrt (canonicalPhaseTimeSpeed β s) = 2 / Real.sqrt (β * s) := by
  unfold canonicalPhaseTimeSpeed
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Deterministic coefficient form of (41) after u(t)=4 log(t)/β.
The statement records the time-speed and square-root-speed substitutions;
it does not assert a stochastic time-change or an Itô formula. -/
theorem canonicalPhaseAngle_physical_coefficients {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (δ spectral : ℝ)
    {p : ℝ × ℝ} (hp : p ≠ 0) {φ : ℝ}
    (hLift : ∃ k : ℤ, φ = canonicalPhasePrincipalAngle p + 4 * Real.pi * (k : ℝ)) :
    Real.sqrt (canonicalPhaseTimeSpeed β s) *
      canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseOne p) =
        (2 / Real.sqrt (β * s)) * (Real.cos φ - 1) ∧
    Real.sqrt (canonicalPhaseTimeSpeed β s) *
      canonicalPhaseAngleDifferential p (canonicalPhaseReversedNoiseTwo p) =
        (2 / Real.sqrt (β * s)) * Real.sin φ ∧
    canonicalPhaseTimeSpeed β s *
      (canonicalPhaseAngleDifferential p
        (canonicalPhaseReversedDrift β δ spectral (canonicalPhaseLogTime β s) p) +
          canonicalPhaseAngleItoCorrection p) =
      spectral - δ * (4 / (β * s)) * Real.sin φ := by
  have h := canonicalPhaseAngle_coefficients_of_lift β δ spectral (canonicalPhaseLogTime β s) hp hLift
  rw [canonicalPhaseTimeSpeed_sqrt,h.1,h.2.1,h.2.2,
    canonicalPhaseAngle_physical_drift hβ.ne' hs]
  exact ⟨rfl,rfl,rfl⟩

end SineBetaMom

end
