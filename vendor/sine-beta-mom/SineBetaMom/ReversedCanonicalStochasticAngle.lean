module

public import SineBetaMom.ReversedCanonicalStochasticTaylor
public import SineBetaMom.CanonicalPhaseLiftLocal

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Dot and cross coordinates are the real and negative imaginary parts of
the ratio's numerator. This fixes the source sign without choosing A≠0. -/
theorem reversedCanonicalStochastic_structure_mul_conj (p d : ℝ × ℝ) :
    canonicalPhaseStructure (p+d) * star (canonicalPhaseStructure p) =
      ⟨canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d,
        -reversedCanonicalStochasticCross p d⟩ := by
  apply Complex.ext <;>
    simp [canonicalPhaseStructure,canonicalPhaseRadiusSq,reversedCanonicalStochasticDot,
      reversedCanonicalStochasticCross,Complex.mul_re,Complex.mul_im] <;> ring

/-- A sufficiently short increment of any genuine continuous phase lift
is exactly the dot/cross arctangent increment. The conditions are relative
to a nonzero frame, so either coordinate may vanish. -/
theorem reversedCanonicalStochasticAngle_eq_phase_sub {p d : ℝ × ℝ} (hp : p ≠ 0)
    (hRe : 0 < canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d)
    {φ ψ : ℝ}
    (hφ : ∃ k : ℤ, φ = canonicalPhasePrincipalAngle p+4*Real.pi*(k : ℝ))
    (hψ : ∃ k : ℤ, ψ = canonicalPhasePrincipalAngle (p+d)+4*Real.pi*(k : ℝ))
    (hShort : |ψ-φ| < 2*Real.pi) :
    ψ-φ = reversedCanonicalStochasticAngleIncrement p d := by
  let W := canonicalPhaseStructure (p+d) * star (canonicalPhaseStructure p)
  have hWR : W.re = canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d := by
    dsimp only [W]
    rw [reversedCanonicalStochastic_structure_mul_conj]
  have hWI : W.im = -reversedCanonicalStochasticCross p d := by
    dsimp only [W]
    rw [reversedCanonicalStochastic_structure_mul_conj]
  have hW : W ≠ 0 := by intro h; have := congrArg Complex.re h; rw [hWR] at this; simp at this; linarith
  have hP : canonicalPhaseStructure p ≠ 0 := canonicalPhaseStructure_ne_zero hp
  have hQ : canonicalPhaseStructure (p+d) ≠ 0 := by
    intro h
    exact hW (by simp only [W,h,zero_mul])
  have hAbs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hWR ▸ hRe))
  have hAtan := Real.arctan_tan (abs_lt.mp hAbs).1 (abs_lt.mp hAbs).2
  rw [Complex.tan_arg,hWI,hWR,neg_div,Real.arctan_neg] at hAtan
  have hArg : reversedCanonicalStochasticAngleIncrement p d / 2 = Complex.arg W := by
    unfold reversedCanonicalStochasticAngleIncrement
    linarith
  have hφA : ((φ/2 : ℝ) : Real.Angle) = (Complex.arg (canonicalPhaseStructure p) : Real.Angle) :=
    canonicalPhase_half_coe_of_four_pi (by simpa only [canonicalPhasePrincipalAngle] using hφ)
  have hψA : ((ψ/2 : ℝ) : Real.Angle) = (Complex.arg (canonicalPhaseStructure (p+d)) : Real.Angle) :=
    canonicalPhase_half_coe_of_four_pi (by simpa only [canonicalPhasePrincipalAngle] using hψ)
  have hCoe : (((ψ-φ)/2 : ℝ) : Real.Angle) = (Complex.arg W : Real.Angle) := by
    rw [show (ψ-φ)/2 = ψ/2-φ/2 by ring,Real.Angle.coe_sub,hψA,hφA]
    dsimp only [W]
    rw [Complex.arg_mul_coe_angle hQ (star_ne_zero.mpr hP)]
    have hConj : (Complex.arg (star (canonicalPhaseStructure p)) : Real.Angle) =
        -(Complex.arg (canonicalPhaseStructure p) : Real.Angle) :=
      Complex.arg_conj_coe_angle _
    rw [hConj]
    rfl
  have hShort' := abs_lt.mp hShort
  have hRange : -Real.pi < (ψ-φ)/2 ∧ (ψ-φ)/2 ≤ Real.pi := by constructor <;> linarith
  have hReal := congrArg Real.Angle.toReal hCoe
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr hRange,Complex.arg_coe_angle_toReal_eq_arg] at hReal
  linarith


/-- The localized cubic Taylor expansion of the actual lifted phase.
The `2π` short-lift condition is automatic on sufficiently fine meshes
of a continuous phase over a compact regular time interval. -/
theorem reversedCanonicalStochasticPhase_remainder_bound {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ M) (hRad : r ≤ canonicalPhaseRadiusSq p)
    (d : ℝ × ℝ) (hd : ‖d‖ ≤ r/(4*M)) {φ ψ : ℝ}
    (hφ : ∃ k : ℤ, φ = canonicalPhasePrincipalAngle p+4*Real.pi*(k : ℝ))
    (hψ : ∃ k : ℤ, ψ = canonicalPhasePrincipalAngle (p+d)+4*Real.pi*(k : ℝ))
    (hShort : |ψ-φ| < 2*Real.pi) :
    |ψ-φ-canonicalPhaseAngleDifferential p d -
      (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p d| ≤
        (20*(2*M/r)^3)*‖d‖^3 := by
  have hP : p ≠ 0 := by
    intro h
    subst p
    norm_num [canonicalPhaseRadiusSq] at hRad
    linarith
  have hD := (reversedCanonicalStochastic_abs_dot_cross_le (d := d) hp).1
  have hSmall := (le_div_iff₀ (by positivity : (0:ℝ)<4*M)).mp hd
  have hRe : 0 < canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d := by
    have hAbs := (abs_le.mp hD).1
    nlinarith
  rw [reversedCanonicalStochasticAngle_eq_phase_sub hP hRe hφ hψ hShort]
  exact reversedCanonicalStochasticAngle_remainder_bound hM hr hp hRad d hd

end SineBetaMom

end
