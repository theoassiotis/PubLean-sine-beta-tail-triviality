module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

/-- The clock width corresponding to a finite vertical shape. -/
noncomputable def cjGaussianProductWidth (s : ℝ) : ℝ := 2 / s

theorem cjGaussianProductWidth_pos {s : ℝ} (hs : 0 < s) :
    0 < cjGaussianProductWidth s := div_pos (by norm_num) hs

theorem tendsto_cjGaussianProductWidth :
    Tendsto cjGaussianProductWidth atTop (𝓝 0) := by
  rw [show cjGaussianProductWidth = (fun s : ℝ => 2 * s⁻¹) from
    funext fun s => div_eq_mul_inv 2 s]
  simpa only [mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 : ℝ)

/-- A unit-mean geometric Gaussian increment, parameterized by its
logarithmic standard deviation. -/
noncomputable def cjGaussianLogNormal (t x : ℝ) : ℝ :=
  Real.exp (t*x - t^2/2)

theorem measurable_cjGaussianLogNormal (t : ℝ) : Measurable (cjGaussianLogNormal t) := by
  unfold cjGaussianLogNormal
  fun_prop

private theorem integral_standardGaussian_exp (t : ℝ) :
    (∫ x, Real.exp (t*x) ∂gaussianReal 0 1) = Real.exp (t^2/2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

private theorem integral_standardGaussian_mul_exp (t : ℝ) :
    (∫ x, x * Real.exp (t*x) ∂gaussianReal 0 1) = t * Real.exp (t^2/2) := by
  have h := hasDerivAt_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (t := t) (by simp)
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at h
  have h' : HasDerivAt (fun t : ℝ => t^2/2) t t := by
    have hp : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hp.div_const (2 : ℝ) using 1; ring
  simpa only [mul_comm] using h.unique h'.exp

theorem integral_cjGaussianLogNormal (t : ℝ) :
    (∫ x, cjGaussianLogNormal t x ∂gaussianReal 0 1) = 1 := by
  simp only [cjGaussianLogNormal, Real.exp_sub]
  rw [integral_div, integral_standardGaussian_exp, div_self (Real.exp_ne_zero _)]

private theorem cjGaussianLogNormal_sq (t x : ℝ) :
    cjGaussianLogNormal t x ^ 2 = Real.exp (-t^2) * Real.exp ((2*t)*x) := by
  rw [cjGaussianLogNormal, pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem memLp_cjGaussianLogNormal (t : ℝ) :
    MemLp (cjGaussianLogNormal t) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (measurable_cjGaussianLogNormal t).aestronglyMeasurable).mpr
  simpa only [cjGaussianLogNormal_sq] using
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2*t)).const_mul (Real.exp (-t^2))

theorem integral_cjGaussianLogNormal_sq (t : ℝ) :
    (∫ x, cjGaussianLogNormal t x ^ 2 ∂gaussianReal 0 1) = Real.exp (t^2) := by
  simp only [cjGaussianLogNormal_sq]
  rw [integral_const_mul, integral_standardGaussian_exp, ← Real.exp_add]
  congr 1
  ring

private theorem integral_cjGaussianLogNormal_mul (t : ℝ) :
    (∫ x, cjGaussianLogNormal t x * x ∂gaussianReal 0 1) = t := by
  simp only [cjGaussianLogNormal, Real.exp_sub]
  have hEq : ∀ x : ℝ, Real.exp (t*x) / Real.exp (t^2/2) * x =
      (x * Real.exp (t*x)) / Real.exp (t^2/2) := fun x => by ring
  simp only [hEq, integral_div, integral_standardGaussian_mul_exp,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

theorem integral_cjGaussianLogNormal_center_sq (t : ℝ) :
    (∫ x, (cjGaussianLogNormal t x - 1)^2 ∂gaussianReal 0 1) = Real.exp (t^2) - 1 := by
  have hL : MemLp (cjGaussianLogNormal t) 2 (gaussianReal 0 1) := memLp_cjGaussianLogNormal t
  have h₁ : Integrable (fun x : ℝ => cjGaussianLogNormal t x ^ 2 - (2 : ℝ) * cjGaussianLogNormal t x)
      (gaussianReal 0 1) :=
    hL.integrable_sq.sub ((hL.integrable (by norm_num)).const_mul 2)
  simp_rw [show ∀ x, (cjGaussianLogNormal t x - 1)^2 =
      (cjGaussianLogNormal t x ^ 2 - 2 * cjGaussianLogNormal t x) + 1 from fun x => by ring]
  rw [integral_add h₁ (integrable_const 1 : Integrable (fun _ : ℝ => (1 : ℝ)) _),
    integral_sub hL.integrable_sq ((hL.integrable (by norm_num)).const_mul 2),
    integral_const_mul, integral_cjGaussianLogNormal_sq, integral_cjGaussianLogNormal,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private theorem integral_cjGaussianLogNormal_center_mul (t : ℝ) :
    (∫ x, (cjGaussianLogNormal t x - 1)*x ∂gaussianReal 0 1) = t := by
  have hG : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hInt : Integrable (fun x : ℝ => cjGaussianLogNormal t x * x) (gaussianReal 0 1) :=
    (memLp_cjGaussianLogNormal t).integrable_mul hG
  simp_rw [sub_mul, one_mul]
  rw [integral_sub hInt (hG.integrable (by norm_num)), integral_cjGaussianLogNormal_mul,
    integral_id_gaussianReal, sub_zero]

/-- Exact mean-square error of the first-order expansion of the
unit-mean geometric Gaussian factor. -/
theorem integral_cjGaussianLogNormal_linear_error (t : ℝ) (ht : t ≠ 0) :
    (∫ x, ((cjGaussianLogNormal t x - 1)/t - x)^2 ∂gaussianReal 0 1) =
      (Real.exp (t^2) - 1)/t^2 - 1 := by
  let F : ℝ → ℝ := fun x => (cjGaussianLogNormal t x - 1)/t
  have hF : MemLp F 2 (gaussianReal 0 1) := by
    simp only [F, div_eq_mul_inv]
    exact ((memLp_cjGaussianLogNormal t).sub (memLp_const 1)).mul_const _
  have hG : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hGsq : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [← variance_of_integral_eq_zero hG.aemeasurable integral_id_gaussianReal,
      variance_fun_id_gaussianReal]
    rfl
  have hFsq : (∫ x, F x ^ 2 ∂gaussianReal 0 1) = (Real.exp (t^2) - 1)/t^2 := by
    simp_rw [F, div_pow]
    rw [integral_div, integral_cjGaussianLogNormal_center_sq]
  have hCross : (∫ x, F x * x ∂gaussianReal 0 1) = 1 := by
    simp_rw [F, div_mul_eq_mul_div]
    rw [integral_div, integral_cjGaussianLogNormal_center_mul, div_self ht]
  have hInt : Integrable (fun x => (2 : ℝ) * (F x * x)) (gaussianReal 0 1) :=
    (hF.integrable_mul hG).const_mul 2
  have hDiff : Integrable (fun x => F x ^ 2 - 2 * (F x * x)) (gaussianReal 0 1) :=
    hF.integrable_sq.sub hInt
  change (∫ x, (F x - x)^2 ∂gaussianReal 0 1) = _
  simp_rw [show ∀ x, (F x - x)^2 = (F x ^ 2 - 2 * (F x * x)) + x^2 from fun x => by ring]
  rw [integral_add hDiff hG.integrable_sq, integral_sub hF.integrable_sq hInt,
    integral_const_mul, hFsq, hCross, hGsq]
  ring

theorem tendsto_cjGaussianLogNormal_variance_per_clock :
    Tendsto (fun s => (Real.exp (cjGaussianProductWidth s)-1)/cjGaussianProductWidth s)
      atTop (𝓝 1) := by
  have h : Tendsto cjGaussianProductWidth atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_cjGaussianProductWidth, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact cjGaussianProductWidth_pos hs⟩
  have he := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [Real.exp_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at he
  exact he.comp h

end SineBetaMom

end
