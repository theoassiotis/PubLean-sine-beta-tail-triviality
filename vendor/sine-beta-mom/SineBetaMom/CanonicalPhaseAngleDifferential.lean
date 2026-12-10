module

public import SineBetaMom.CanonicalPhaseAngle
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Coordinate gradient of twice arg(A-iB). -/
noncomputable def canonicalPhaseAngleGradient (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2 / canonicalPhaseRadiusSq p, -2 * p.1 / canonicalPhaseRadiusSq p)

noncomputable def canonicalPhaseAngleDifferential (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (canonicalPhaseAngleGradient p).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (canonicalPhaseAngleGradient p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The Hessian as the derivative of the coordinate gradient. -/
noncomputable def canonicalPhaseAngleHessian (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-4 * p.1 * p.2 / canonicalPhaseRadiusSq p ^ (2 : ℕ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p ^ (2 : ℕ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((2 * (p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ)) / canonicalPhaseRadiusSq p ^ (2 : ℕ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (4 * p.1 * p.2 / canonicalPhaseRadiusSq p ^ (2 : ℕ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_canonicalPhaseAngle {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    HasFDerivAt canonicalPhaseAngle (canonicalPhaseAngleDifferential p) p := by
  have hX : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hInv := (hasDerivAt_inv hA).comp_hasFDerivAt p hX
  have h := ((hY.mul hInv).arctan).const_mul (-2)
  have hR : p.1 ^ (2 : ℕ) + p.2 ^ (2 : ℕ) ≠ 0 := (canonicalPhaseRadiusSq_pos_of_fst hA).ne'
  convert h using 1 <;> ext v <;>
    simp [canonicalPhaseAngle, canonicalPhaseAngleDifferential, canonicalPhaseAngleGradient,
      canonicalPhaseRadiusSq, ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv] <;>
    field_simp [hA,hR] <;> ring

theorem contDiffAt_canonicalPhaseAngle {p : ℝ × ℝ} (hA : p.1 ≠ 0) :
    ContDiffAt ℝ 2 canonicalPhaseAngle p := by
  unfold canonicalPhaseAngle
  simpa only [smul_eq_mul, Pi.div_apply] using! ContDiffAt.const_smul (-2 : ℝ)
    ((contDiffAt_snd.div contDiffAt_fst hA).arctan)

/-- The rational gradient extends smoothly to every nonzero pair, even
when the particular horizontal arctan chart is unavailable. -/
theorem hasFDerivAt_canonicalPhaseAngleGradient {p : ℝ × ℝ}
    (hR : canonicalPhaseRadiusSq p ≠ 0) :
    HasFDerivAt canonicalPhaseAngleGradient (canonicalPhaseAngleHessian p) p := by
  have hX : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hRad := (hX.pow 2).add (hY.pow 2)
  have hR' : p.1 ^ (2 : ℕ) + p.2 ^ (2 : ℕ) ≠ 0 := hR
  have hInv := (hasDerivAt_inv hR').comp_hasFDerivAt p hRad
  have hA := (hY.const_mul 2).mul hInv
  have hB := (hX.const_mul (-2)).mul hInv
  have h := hA.prodMk hB
  convert h using 1 <;> ext v <;>
    simp [canonicalPhaseAngleGradient, canonicalPhaseAngleHessian, canonicalPhaseRadiusSq,
      ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv] <;>
    field_simp [hR'] <;> ring

end SineBetaMom

end
