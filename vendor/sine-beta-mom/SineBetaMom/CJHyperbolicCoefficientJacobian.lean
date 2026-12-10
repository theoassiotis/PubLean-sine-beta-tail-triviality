module

public import SineBetaMom.CJHyperbolicCoefficient
import Mathlib.Tactic.FinCases

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace SineBetaMom

/-- A real-linear map of the complex plane specified by its real matrix. -/
noncomputable def cjRealLinearMap (a b c d : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (⟨a, c⟩ : ℂ) + Complex.imCLM.smulRight (⟨b, d⟩ : ℂ)

theorem cjRealLinearMap_det (a b c d : ℝ) :
    (cjRealLinearMap a b c d).det = a * d - b * c := by
  change LinearMap.det (cjRealLinearMap a b c d).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hM : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (cjRealLinearMap a b c d).toLinearMap = !![a, b; c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, cjRealLinearMap, Complex.coe_basisOneI,
        Complex.coe_basisOneI_repr]
  rw [hM, Matrix.det_fin_two]
  rfl

/-- Fréchet derivative of the inverse chart, with real coordinates ordered `(y,t)`. -/
noncomputable def cjHyperbolicInverseDeriv (y t : ℝ) : ℂ →L[ℝ] ℂ :=
  cjRealLinearMap
    (2 / ((1 + y) ^ 2 * (1 + t ^ 2)))
    (4 * t / ((1 + y) * (1 + t ^ 2) ^ 2))
    (2 * t / ((1 + y) ^ 2 * (1 + t ^ 2)))
    (2 * (t ^ 2 - 1) / ((1 + y) * (1 + t ^ 2) ^ 2))

theorem cjHyperbolicInverseDeriv_det (y t : ℝ) (hy : 1 + y ≠ 0) :
    (cjHyperbolicInverseDeriv y t).det = -cjHyperbolicJacobian y t := by
  rw [cjHyperbolicInverseDeriv, cjRealLinearMap_det, cjHyperbolicJacobian]
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem abs_cjHyperbolicInverseDeriv_det {y : ℝ} (hy : 0 < y) (t : ℝ) :
    |(cjHyperbolicInverseDeriv y t).det| = cjHyperbolicJacobian y t := by
  rw [cjHyperbolicInverseDeriv_det y t (by positivity), abs_neg,
    abs_of_pos (by unfold cjHyperbolicJacobian; positivity)]

theorem hasFDerivAt_cjHyperbolicInverse {z : ℂ} (hz : 1 + z.re ≠ 0) :
    HasFDerivAt (fun p : ℂ => cjHyperbolicInverse p.re p.im)
      (cjHyperbolicInverseDeriv z.re z.im) z := by
  let D : ℝ := (1 + z.re) * (1 + z.im ^ 2)
  have hD : D ≠ 0 := mul_ne_zero hz (by positivity)
  have hd : HasFDerivAt (fun p : ℂ => (1 + p.re) * (1 + p.im ^ 2))
      ((1 + z.im ^ 2) • Complex.reCLM + ((1 + z.re) * (2 * z.im)) • Complex.imCLM) z := by
    convert ((Complex.reCLM.hasFDerivAt.const_add 1).mul
      ((Complex.imCLM.hasFDerivAt.pow 2).const_add 1)) using 1
    · funext p
      simp [Pi.mul_apply, add_comm]
    · simp [add_comm, smul_smul]
  have hInv := (hasDerivAt_inv hD).comp_hasFDerivAt z hd
  have hr := (hInv.const_mul (2 : ℝ)).const_sub 1
  have hi := (Complex.imCLM.hasFDerivAt.const_mul (-2 : ℝ)).mul hInv
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hr).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hi).mul_const Complex.I)
  convert h using 1
  · funext p
    change (⟨1 - 2 / ((1 + p.re) * (1 + p.im ^ 2)),
      -2 * p.im / ((1 + p.re) * (1 + p.im ^ 2))⟩ : ℂ) =
      ((1 - 2 * (((1 + p.re) * (1 + p.im ^ 2))⁻¹) : ℝ) : ℂ) +
        (((-2 * p.im * (((1 + p.re) * (1 + p.im ^ 2))⁻¹)) : ℝ) : ℂ) * Complex.I
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, div_eq_mul_inv]
  · ext p
    apply Complex.ext <;>
      simp only [cjHyperbolicInverseDeriv, cjRealLinearMap,
        add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.real_smul,
        Complex.ofReal_re, Complex.ofReal_im,
        sub_zero, zero_add, add_zero, zero_mul, D]
    all_goals simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, zero_add, add_zero, sub_zero]
    all_goals field_simp [hD, hz]
    all_goals ring

end SineBetaMom

end
