module

public import SineBetaMom.CanonicalPhaseLiftLocal
public import SineBetaMom.CJTerminalPhase

@[expose] public section

noncomputable section

open unitInterval

namespace SineBetaMom

/-- The real terminal pairing in a normalized half-angle chart. Nonvanishing
of the canonical vector suffices; no division by its second coordinate is used. -/
theorem canonicalPhaseTerminal_cos_half_sub {p : ℝ × ℝ} (hp : p ≠ 0)
    (q : ℝ) {θ : ℝ}
    (hLift : ∃ k : ℤ, θ = canonicalPhasePrincipalAngle p + 4 * Real.pi * (k : ℝ)) :
    Real.cos (θ / 2 - Real.arctan q) =
      (p.1 - q * p.2) / (‖canonicalPhaseStructure p‖ * Real.sqrt (1 + q ^ 2)) := by
  obtain ⟨k, hk⟩ := hLift
  have hθ : θ / 2 - Real.arctan q =
      Complex.arg (canonicalPhaseStructure p) - Real.arctan q + (k : ℝ) * (2 * Real.pi) := by
    unfold canonicalPhasePrincipalAngle at hk
    linarith
  rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_sub,
    Complex.cos_arg (canonicalPhaseStructure_ne_zero hp), Complex.sin_arg,
    Real.cos_arctan, Real.sin_arctan]
  change p.1 / ‖canonicalPhaseStructure p‖ * (1 / Real.sqrt (1 + q ^ 2)) +
    (-p.2 / ‖canonicalPhaseStructure p‖) * (q / Real.sqrt (1 + q ^ 2)) = _
  have hN := (norm_pos_iff.mpr (canonicalPhaseStructure_ne_zero hp)).ne'
  have hS : Real.sqrt (1 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hN, hS]
  ring

/-- Exact terminal phase congruence for every real boundary parameter.
The statement includes `q = 0` and canonical vectors with second coordinate
zero. The latter cannot satisfy the terminal zero condition when nonzero. -/
theorem canonicalPhaseTerminal_zero_iff {p : ℝ × ℝ} (hp : p ≠ 0)
    (q : ℝ) {θ : ℝ}
    (hLift : ∃ k : ℤ, θ = canonicalPhasePrincipalAngle p + 4 * Real.pi * (k : ℝ)) :
    p.1 - q * p.2 = 0 ↔
      ∃ j : ℤ, θ = cjTerminalPhase q + 2 * Real.pi * (j : ℝ) := by
  have hN := (norm_pos_iff.mpr (canonicalPhaseStructure_ne_zero hp)).ne'
  have hS : Real.sqrt (1 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos : p.1 - q * p.2 = 0 ↔ Real.cos (θ / 2 - Real.arctan q) = 0 := by
    rw [canonicalPhaseTerminal_cos_half_sub hp q hLift, div_eq_zero_iff]
    simp [mul_ne_zero hN hS]
  rw [hcos, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    unfold cjTerminalPhase
    linarith
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    unfold cjTerminalPhase at hj
    linarith

/-- The terminal comparison at the endpoint of the normalized joint lift.
Time one here is the terminal endpoint corresponding to time zero after the
source's reversal. -/
theorem canonicalVectorPhaseLift_terminal_zero_iff
    {A : Type*} [TopologicalSpace A] (P : C(A × I, ℝ × ℝ))
    (hne : ∀ x, P x ≠ 0) (hre : ∀ a, 0 < (P (a, 0)).1)
    (him : ∀ a, (P (a, 0)).2 = 0) (a : A) (q : ℝ) :
    (P (a, 1)).1 - q * (P (a, 1)).2 = 0 ↔
      ∃ j : ℤ, canonicalVectorPhaseLift P hne hre him (a, 1) =
        cjTerminalPhase q + 2 * Real.pi * (j : ℝ) := by
  exact canonicalPhaseTerminal_zero_iff (hne (a, 1)) q
    (canonicalVectorPhaseLift_eq_principal_add_four_pi P hne hre him a 1)

end SineBetaMom

end
