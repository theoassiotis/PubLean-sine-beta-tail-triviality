module

public import SineBetaMom.Processes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- The structure function in Li--Valkó v1 Theorem 18: A-iB. -/
def canonicalPhaseStructure (p : ℝ × ℝ) : ℂ := ⟨p.1,-p.2⟩

/-- A smooth local lift of twice the argument on the chart A≠0.
It is the principal twice-argument on the right half-plane. -/
noncomputable def canonicalPhaseAngle (p : ℝ × ℝ) : ℝ := -2 * Real.arctan (p.2 / p.1)

/-- The complementary smooth chart, with the lower-half-plane branch. -/
noncomputable def canonicalPhaseAngleVertical (p : ℝ × ℝ) : ℝ :=
  2 * Real.arctan (p.1 / p.2) - Real.pi

noncomputable def canonicalPhaseRadiusSq (p : ℝ × ℝ) : ℝ := p.1 ^ (2 : ℕ) + p.2 ^ (2 : ℕ)

theorem canonicalPhaseStructure_eq (p : ℝ × ℝ) :
    canonicalPhaseStructure p = (p.1 : ℂ) - Complex.I * (p.2 : ℂ) := by
  apply Complex.ext <;> simp [canonicalPhaseStructure]

theorem canonicalPhaseAngle_eq_two_arg {p : ℝ × ℝ} (hA : 0 < p.1) :
    canonicalPhaseAngle p = 2 * Complex.arg (canonicalPhaseStructure p) := by
  have hArg : |Complex.arg (canonicalPhaseStructure p)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA)
  have h := Real.arctan_tan (abs_lt.mp hArg).1 (abs_lt.mp hArg).2
  rw [Complex.tan_arg] at h
  change Real.arctan ((-p.2) / p.1) = Complex.arg (canonicalPhaseStructure p) at h
  rw [neg_div, Real.arctan_neg] at h
  unfold canonicalPhaseAngle
  linarith

theorem canonicalPhaseRadiusSq_pos_of_fst {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    0 < canonicalPhaseRadiusSq p := by
  unfold canonicalPhaseRadiusSq
  nlinarith [sq_pos_of_ne_zero hA, sq_nonneg p.2]

theorem canonicalPhaseRadiusSq_pos_of_snd {p : ℝ × ℝ} (hB : p.2 ≠ 0) :
    0 < canonicalPhaseRadiusSq p := by
  unfold canonicalPhaseRadiusSq
  nlinarith [sq_pos_of_ne_zero hB, sq_nonneg p.1]

private theorem canonicalPhase_sin_atan (x : ℝ) :
    Real.sin (-2 * Real.arctan x) = -2 * x / (1 + x ^ (2 : ℕ)) := by
  rw [show -2 * Real.arctan x = -(2 * Real.arctan x) by ring,
    Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hS := (Real.sqrt_pos.2 (show 0 < 1 + x ^ (2 : ℕ) by positivity)).ne'
  field_simp [hS]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ (2 : ℕ))]

private theorem canonicalPhase_cos_atan (x : ℝ) :
    Real.cos (-2 * Real.arctan x) = (1 - x ^ (2 : ℕ)) / (1 + x ^ (2 : ℕ)) := by
  rw [show -2 * Real.arctan x = -(2 * Real.arctan x) by ring,
    Real.cos_neg, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

theorem sin_canonicalPhaseAngle {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    Real.sin (canonicalPhaseAngle p) = -2 * p.1 * p.2 / canonicalPhaseRadiusSq p := by
  rw [canonicalPhaseAngle, canonicalPhase_sin_atan]
  have hR := (canonicalPhaseRadiusSq_pos_of_fst hA).ne'
  unfold canonicalPhaseRadiusSq at *
  field_simp [hA,hR]

theorem cos_canonicalPhaseAngle {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    Real.cos (canonicalPhaseAngle p) = (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p := by
  rw [canonicalPhaseAngle, canonicalPhase_cos_atan]
  have hR := (canonicalPhaseRadiusSq_pos_of_fst hA).ne'
  unfold canonicalPhaseRadiusSq at *
  field_simp [hA,hR]

end SineBetaMom

end
