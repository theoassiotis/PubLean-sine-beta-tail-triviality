module

public import SineBetaMom.CJHyperbolicCoefficient
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace SineBetaMom

/-- Real and (negated) imaginary parts of the affine increment in (21). -/
noncomputable def finiteJacobiW (γ : ℂ) : ℝ := (cjAffineIncrement γ).re

noncomputable def finiteJacobiV (γ : ℂ) : ℝ := -(cjAffineIncrement γ).im

theorem cjAffineIncrement_eq_w_sub_iv (γ : ℂ) :
    cjAffineIncrement γ = (finiteJacobiW γ : ℂ) - (finiteJacobiV γ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [finiteJacobiW, finiteJacobiV]

/-- The coefficient of the vertical increment in (22). The denominator is
positive whenever the modified coefficient differs from the excluded point. -/
theorem one_add_finiteJacobiW_eq (γ : ℂ) (hγ : γ ≠ 1) :
    1 + finiteJacobiW γ = (1 - ‖γ‖^2) / ‖1-γ‖^2 := by
  have hNorm : Complex.normSq (1 - γ) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγ.symm))
  unfold finiteJacobiW cjAffineIncrement
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  field_simp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub, Complex.mul_re, Complex.mul_im,
    show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl]
  ring

/-- Complex Szegő transfer before multiplication by the spectral diagonal. -/
noncomputable def finiteJacobiSzegoTransfer (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (1 - γ), -γ / (1 - γ);
    -conj γ / (1 - conj γ), 1 / (1 - conj γ)]

/-- Convert C² coordinates (A,B) to (A−iB,A+iB). -/
def finiteJacobiBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -Complex.I; 1, Complex.I]

noncomputable def finiteJacobiAffine (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -(finiteJacobiV γ : ℂ); 0, (1 + finiteJacobiW γ : ℝ)]

/-- The affine normalization matrix in (23), acting on complex vectors. -/
def finiteJacobiX (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -(x : ℂ); 0, (y : ℂ)]

noncomputable def finiteJacobiXInv (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (x : ℂ) / y; 0, 1 / (y : ℂ)]

noncomputable def finiteJacobiRotation (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos t, Complex.sin t; -Complex.sin t, Complex.cos t]

noncomputable def finiteJacobiPhaseDiagonal (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))]

@[simp] theorem finiteJacobiX_zero_one : finiteJacobiX 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finiteJacobiX]

theorem finiteJacobiX_mul_inv (x y : ℝ) (hy : y ≠ 0) :
    finiteJacobiX x y * finiteJacobiXInv x y = 1 := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [finiteJacobiX, finiteJacobiXInv, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hy']
  field_simp
  simp

theorem finiteJacobiX_inv_mul (x y : ℝ) (hy : y ≠ 0) :
    finiteJacobiXInv x y * finiteJacobiX x y = 1 := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [finiteJacobiX, finiteJacobiXInv, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hy']

theorem finiteJacobiAffine_mul_X (γ : ℂ) (x y : ℝ) :
    finiteJacobiAffine γ * finiteJacobiX x y =
      finiteJacobiX (x + finiteJacobiV γ * y) ((1 + finiteJacobiW γ) * y) := by
  rw [finiteJacobiAffine, finiteJacobiX, Matrix.mul_fin_two, finiteJacobiX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

private theorem finiteJacobiSzegoTransfer_eq_increment (γ : ℂ) (hγ : γ ≠ 1) :
    finiteJacobiSzegoTransfer γ =
      !![1 + cjAffineIncrement γ / 2, -cjAffineIncrement γ / 2;
        -conj (cjAffineIncrement γ) / 2, 1 + conj (cjAffineIncrement γ) / 2] := by
  have hSub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hBar : 1 - conj γ ≠ 0 := by
    intro h
    have hc : conj γ = 1 := (sub_eq_zero.mp h).symm
    exact hγ (by simpa using congrArg (starRingEnd ℂ) hc)
  have hTwo : conj (2 : ℂ) = 2 := Complex.conj_natCast 2
  unfold finiteJacobiSzegoTransfer cjAffineIncrement
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hTwo] <;> field_simp <;> ring

/-- The Szegő transfer agrees with the affine step in the two-coordinate
basis, including the singular terminal coefficient. -/
theorem finiteJacobiSzegoTransfer_mul_basis (γ : ℂ) (hγ : γ ≠ 1) :
    finiteJacobiSzegoTransfer γ * finiteJacobiBasis = finiteJacobiBasis * finiteJacobiAffine γ := by
  rw [finiteJacobiSzegoTransfer_eq_increment γ hγ, finiteJacobiBasis, finiteJacobiAffine,
    Matrix.mul_fin_two, Matrix.mul_fin_two, cjAffineIncrement_eq_w_sub_iv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- Conjugating diag(exp(it),exp(−it)) into the (A,B) basis gives the
clockwise rotation whose generator is −J. -/
theorem finiteJacobiPhaseDiagonal_mul_basis (t : ℂ) :
    finiteJacobiPhaseDiagonal t * finiteJacobiBasis = finiteJacobiBasis * finiteJacobiRotation t := by
  have hNeg : Complex.exp (-(t * Complex.I)) = Complex.cos t - Complex.sin t * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [finiteJacobiPhaseDiagonal, finiteJacobiBasis, finiteJacobiRotation, Matrix.mul_fin_two,
    Matrix.mul_fin_two, Complex.exp_mul_I, hNeg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

end SineBetaMom

end
