module

public import SineBetaMom.CartwrightHadamard
public import SineBetaMom.FiniteJacobiDiracZeros
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

theorem differentiable_centredQ {N : ℕ} (θ : Angles N) :
    Differentiable ℂ (centredQ θ) := by
  unfold centredQ scaledQ q
  refine Differentiable.mul (Differentiable.fun_finsetProd ?_) (by fun_prop)
  intro j _
  fun_prop

theorem centredQ_zero_of_no_unitPoint_one {N : ℕ} (θ : Angles N)
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) : centredQ θ 0 = 1 := by
  have hSub (j : Fin N) : 1 - unitPoint (θ j) ≠ 0 := sub_ne_zero.mpr (hAtOne j).symm
  simp [centredQ, scaledQ, q, hSub]

private theorem norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have ha : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using le_abs_self z.im
  have hb : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using neg_le_abs z.im
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h₂]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private theorem norm_centredQ_le_exp_half {N : ℕ} (hN : 0 < N) (θ : Angles N) (z : ℂ) :
    ‖centredQ θ z‖ ≤ Real.exp (‖z‖ / 2) * ∏ j, ‖Complex.sin ((θ j : ℂ)/2)‖⁻¹ := by
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hDen : 0 < 2 * (N : ℝ) := by positivity
  have hCoeff (j : Fin N) :
      |(((θ j : ℂ)/2) - z/(2*(N:ℂ))).im| ≤ ‖z‖ / (2 * (N : ℝ)) := by
    have hA : (θ j : ℂ)/2 = ((θ j / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hB : 2 * (N : ℂ) = ((2 * (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hA, hB, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    exact (Complex.abs_im_le_norm _).trans_eq (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDen])
  rw [centredQ_eq_finiteJacobiSinProduct hN θ]
  calc
    _ ≤ ∏ j : Fin N, ‖Complex.sin ((θ j : ℂ)/2 - z/(2*(N:ℂ))) /
        Complex.sin ((θ j : ℂ)/2)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ j : Fin N, Real.exp (‖z‖ / (2 * (N : ℝ))) * ‖Complex.sin ((θ j : ℂ)/2)‖⁻¹ := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        ((norm_complex_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr (hCoeff j)))
        (inv_nonneg.mpr (norm_nonneg _))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 2
      field_simp

/-- The finite centered Jacobi function has exponential type, with growth
at most a node-dependent constant times `exp (‖z‖ / 2)`. -/
theorem cartwrightExponentialBound_centredQ {N : ℕ} (hN : 0 < N) (θ : Angles N) :
    CartwrightExponentialBound (centredQ θ) := by
  let C := ∏ j, ‖Complex.sin ((θ j : ℂ)/2)‖⁻¹
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  have hConst : C ≤ Real.exp (1 + C) := by
    linarith [Real.add_one_le_exp (1 + C)]
  refine ⟨Real.exp (1 + C), Real.one_lt_exp_iff.mpr (by positivity), fun z => ?_⟩
  calc
    ‖centredQ θ z‖ ≤ Real.exp (‖z‖ / 2) * C := norm_centredQ_le_exp_half hN θ z
    _ ≤ Real.exp (‖z‖ / 2) * Real.exp (1 + C) :=
      mul_le_mul_of_nonneg_left hConst (Real.exp_nonneg _)
    _ = Real.exp (‖z‖ / 2 + (1 + C)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((1 + C) * (1 + ‖z‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hC (norm_nonneg z), norm_nonneg z]
    _ = (Real.exp (1 + C))^(1 + ‖z‖) := Real.exp_mul _ _

end SineBetaMom

end
