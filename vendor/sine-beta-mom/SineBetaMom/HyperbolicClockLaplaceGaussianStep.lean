module

public import SineBetaMom.HyperbolicClockLaplaceTaylor
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

noncomputable def hyperbolicClockGaussianAbsoluteThird : ℝ :=
  ∫ z, |z|^3 ∂gaussianReal 0 1

noncomputable def hyperbolicClockGaussianTaylorBound (c : ℝ) : ℝ :=
  (104/6) * 4 * (hyperbolicClockGaussianAbsoluteThird + c^3) + 6*c^2

noncomputable def hyperbolicClockGaussianStepBound (c : ℝ) : ℝ :=
  hyperbolicClockGaussianTaylorBound c + 8*((c+1)*c)

theorem hyperbolicClockGaussianStepBound_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ hyperbolicClockGaussianStepBound c := by
  have h : 0 ≤ hyperbolicClockGaussianAbsoluteThird := integral_nonneg fun z => by positivity
  unfold hyperbolicClockGaussianStepBound hyperbolicClockGaussianTaylorBound
  positivity

private theorem integral_gaussianReal_zero_one_sq :
    ∫ z, z^2 ∂gaussianReal 0 1 = (1 : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

private theorem integrable_gaussianReal_zero_one_id :
    Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)

private theorem integrable_gaussianReal_zero_one_sq :
    Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (p := 2) (by norm_num)

private theorem integrable_gaussianReal_zero_one_abs_cube :
    Integrable (fun z : ℝ => |z|^3) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (p := 3) (by norm_num)

private theorem sq_le_mul_sqrt {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    h^2 ≤ h * Real.sqrt h := by
  have hs := Real.sqrt_nonneg h
  have hs1 : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh1
  have hhs : h ≤ Real.sqrt h := by
    nlinarith [Real.sq_sqrt hh, mul_nonneg hs (sub_nonneg.mpr hs1)]
  nlinarith [mul_nonneg hh (sub_nonneg.mpr hhs)]

private theorem gaussian_step_abs_cube_le {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (z : ℝ) :
    |Real.sqrt h*z - c*h|^3 ≤ 4 * (h * Real.sqrt h) * (|z|^3 + c^3) := by
  let u := Real.sqrt h * |z|
  let v := c*h
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hv : 0 ≤ v := mul_nonneg hc hh
  have hUV : |Real.sqrt h*z - c*h| ≤ u+v := by
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg h), abs_of_nonneg hc, abs_of_nonneg hh, u, v]
      using abs_sub (Real.sqrt h*z) (c*h)
  have hu₃ : u^3 = (h*Real.sqrt h) * |z|^3 := by
    unfold u
    rw [mul_pow, pow_succ (Real.sqrt h) 2, Real.sq_sqrt hh]
  have hh₃ : h^3 ≤ h * Real.sqrt h := by
    refine le_trans ?_ (sq_le_mul_sqrt hh hh1)
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have hv₃ : v^3 ≤ c^3 * (h*Real.sqrt h) := by
    unfold v
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hh₃ (by positivity)
  calc
    _ ≤ (u+v)^3 := pow_le_pow_left₀ (abs_nonneg _) hUV 3
    _ ≤ 4 * (u^3+v^3) := by nlinarith [mul_nonneg (add_nonneg hu hv) (sq_nonneg (u-v))]
    _ ≤ _ := by rw [hu₃]; linarith only [hv₃]

theorem abs_integral_hyperbolicClockGaussianTaylorError_le {c rate h : ℝ}
    (hc : 0 < c) (hr : 0 ≤ rate) (hh : 0 ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    |(∫ z, hyperbolicClockLaplace c rate (x + Real.sqrt h*z - c*h) ∂gaussianReal 0 1) -
      (hyperbolicClockLaplace c rate x +
        h * ((rate * Real.exp (2*x)) * hyperbolicClockLaplace c rate x))|
      ≤ hyperbolicClockGaussianTaylorBound c * (h*Real.sqrt h) := by
  let f := hyperbolicClockLaplace c rate
  let f₁ := hyperbolicClockLaplaceD1 c rate x
  let f₂ := hyperbolicClockLaplaceD2 c rate x
  let μ := gaussianReal 0 1
  let D (z : ℝ) := Real.sqrt h*z - c*h
  let Q (z : ℝ) := f x + f₁ * D z + (1/2) * f₂ * (D z)^2
  let W (z : ℝ) := f (x + D z)
  let M (z : ℝ) := (104/6) * (4*(h*Real.sqrt h)) * (|z|^3 + c^3)
  have hDW : ∀ z, |W z - Q z| ≤ M z := by
    intro z
    have h₁ := abs_hyperbolicClockLaplace_quadratic_error_le hc hr x (x + D z)
    rw [add_sub_cancel_left] at h₁
    refine h₁.trans ?_
    calc
      _ ≤ (104/6 : ℝ) * (4 * (h * Real.sqrt h) * (|z|^3 + c^3)) :=
        mul_le_mul_of_nonneg_left (gaussian_step_abs_cube_le hc.le hh hh1 z) (by norm_num)
      _ = M z := by unfold M; ring
  have hDI : Integrable D μ := (integrable_gaussianReal_zero_one_id.const_mul _).sub (integrable_const _)
  have hSq (z : ℝ) : D z ^ 2 = h*z^2 + (-(2*Real.sqrt h*(c*h))) * z + (c*h)^2 := by
    unfold D
    calc
      _ = (Real.sqrt h)^2*z^2 + (-(2*Real.sqrt h*(c*h))) * z + (c*h)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hh]
  have hDI2 : Integrable (fun z => D z ^ 2) μ := by
    simp_rw [hSq]
    exact (((integrable_gaussianReal_zero_one_sq.const_mul _).add
      (integrable_gaussianReal_zero_one_id.const_mul _)).add (integrable_const _))
  have hD1 : ∫ z, D z ∂μ = -(c*h) := by
    unfold D
    rw [integral_sub (integrable_gaussianReal_zero_one_id.const_mul _) (integrable_const _)]
    change (∫ z, Real.sqrt h*z ∂gaussianReal 0 1) -
      (∫ _z, c*h ∂gaussianReal 0 1) = _
    rw [integral_const_mul, integral_id_gaussianReal]
    simp
  have hD2 : ∫ z, D z ^ 2 ∂μ = h + (c*h)^2 := by
    simp_rw [hSq]
    have hA : Integrable (fun z => h*z^2) μ := integrable_gaussianReal_zero_one_sq.const_mul h
    have hB : Integrable (fun z => (-(2*Real.sqrt h*(c*h)))*z) μ :=
      integrable_gaussianReal_zero_one_id.const_mul _
    have hAB : Integrable (fun z => h*z^2 + (-(2*Real.sqrt h*(c*h)))*z) μ := hA.add hB
    rw [integral_add hAB (integrable_const ((c*h)^2)), integral_add hA hB,
      integral_const_mul, integral_const_mul]
    simp [μ, integral_gaussianReal_zero_one_sq, integral_id_gaussianReal]
  have hQI : Integrable Q μ :=
    ((integrable_const (f x)).add (hDI.const_mul f₁)).add (hDI2.const_mul _)
  have hQ : ∫ z, Q z ∂μ =
      f x + h * ((rate*Real.exp (2*x))*f x) + (1/2)*f₂*(c*h)^2 := by
    have hGen := hyperbolicClockLaplace_generator_eq hc hr x
    change (1/2)*f₂-c*f₁ = (rate*Real.exp (2*x))*f x at hGen
    unfold Q
    have hA : Integrable (fun _z => f x) μ := integrable_const _
    have hB : Integrable (fun z => f₁ * D z) μ := hDI.const_mul f₁
    have hAB : Integrable (fun z => f x + f₁ * D z) μ := hA.add hB
    have hC : Integrable (fun z => (1/2 : ℝ) * f₂ * (D z)^2) μ := hDI2.const_mul _
    rw [integral_add hAB hC, integral_add hA hB,
      integral_const_mul, integral_const_mul, hD1, hD2, integral_const]
    simp only [μ, probReal_univ, one_smul]
    rw [← hGen]
    ring
  have hWI : Integrable W μ := by
    have hCont : Continuous W := (contDiff_hyperbolicClockLaplace hc hr).continuous.comp (by unfold D; fun_prop)
    apply Integrable.of_bound hCont.measurable.aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      have hw := hyperbolicClockLaplace_mem_Icc hc hr (x+D z)
      exact (Real.norm_of_nonneg hw.1).trans_le hw.2
  have hMI : Integrable M μ :=
    (integrable_gaussianReal_zero_one_abs_cube.add (integrable_const _)).const_mul _
  have hM : ∫ z, M z ∂μ = (104/6) * (4*(h*Real.sqrt h)) * (hyperbolicClockGaussianAbsoluteThird + c^3) := by
    unfold M
    rw [integral_const_mul, integral_add integrable_gaussianReal_zero_one_abs_cube (integrable_const _)]
    simp [hyperbolicClockGaussianAbsoluteThird]
  have hDiff : |(∫ z, W z ∂μ) - (∫ z, Q z ∂μ)| ≤ ∫ z, M z ∂μ := by
    rw [← integral_sub hWI hQI]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae (hWI.sub hQI).abs hMI (Eventually.of_forall hDW))
  have hRest : |(1/2)*f₂*(c*h)^2| ≤ 6*c^2*(h*Real.sqrt h) := by
    rw [abs_mul ((1/2)*f₂), abs_mul (1/2 : ℝ) f₂,
      abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num), abs_of_nonneg (sq_nonneg (c*h))]
    have hf₂ := abs_hyperbolicClockLaplaceD2_le hc hr x
    change |f₂| ≤ 12 at hf₂
    calc
      _ ≤ (1/2) * 12 * (c*h)^2 := by gcongr
      _ = (6*c^2) * h^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le_mul_sqrt hh hh1) (by positivity)
  change |(∫ z, f (x+Real.sqrt h*z-c*h) ∂μ) - _| ≤ _
  have hW : (fun z => f (x+Real.sqrt h*z-c*h)) = W := by
    ext z
    unfold W D
    congr 1
    ring
  rw [hW]
  calc
    _ = |((∫ z, W z ∂μ) - (∫ z, Q z ∂μ)) + ((1/2)*f₂*(c*h)^2)| := by
      rw [hQ]
      congr 1
      unfold f
      ring
    _ ≤ |(∫ z, W z ∂μ) - (∫ z, Q z ∂μ)| + |(1/2)*f₂*(c*h)^2| := abs_add_le _ _
    _ ≤ (∫ z, M z ∂μ) + 6*c^2*(h*Real.sqrt h) := add_le_add hDiff hRest
    _ = _ := by rw [hM]; unfold hyperbolicClockGaussianTaylorBound; ring

private theorem zero_le_one_sub_killed_linear (v : ℝ) :
    0 ≤ 1 - (1+v)*Real.exp (-v) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

private theorem one_sub_killed_linear_le_sq {v : ℝ} (hv : 0 ≤ v) :
    1 - (1+v)*Real.exp (-v) ≤ v^2 := by
  have h : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
  nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]

/-- A single killed Gaussian step changes the inverse-gamma test by a
uniform (O(h^{3/2})) at spacings (0le hle1). -/
theorem abs_hyperbolicClockKilledGaussianStepError_le {c rate h : ℝ}
    (hc : 0 < c) (hr : 0 ≤ rate) (hh : 0 ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    |Real.exp (-(h*(rate*Real.exp (2*x)))) *
      (∫ z, hyperbolicClockLaplace c rate (x + Real.sqrt h*z - c*h) ∂gaussianReal 0 1) -
        hyperbolicClockLaplace c rate x| ≤ hyperbolicClockGaussianStepBound c * (h*Real.sqrt h) := by
  let V := rate * Real.exp (2*x)
  let v := h*V
  let a := Real.exp (-v)
  let f := hyperbolicClockLaplace c rate x
  let E := ∫ z, hyperbolicClockLaplace c rate (x + Real.sqrt h*z - c*h) ∂gaussianReal 0 1
  have hV : 0 ≤ V := mul_nonneg hr (Real.exp_pos _).le
  have hv : 0 ≤ v := mul_nonneg hh hV
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have hf : 0 ≤ f := (hyperbolicClockLaplace_mem_Icc hc hr x).1
  have hTaylor : |E - (f+h*(V*f))| ≤ hyperbolicClockGaussianTaylorBound c*(h*Real.sqrt h) :=
    abs_integral_hyperbolicClockGaussianTaylorError_le hc hr hh hh1 x
  have hKill : (1-(1+v)*a)*f ≤ h^2 * (8*((c+1)*c)) := by
    calc
      _ ≤ v^2*f := mul_le_mul_of_nonneg_right (one_sub_killed_linear_le_sq hv) hf
      _ = h^2 * (V^2*f) := by unfold v; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hyperbolicClockLaplace_potential_sq_le hc hr x) (sq_nonneg _)
  have hOne : 0 ≤ 1 - (1+v)*a := zero_le_one_sub_killed_linear v
  change |a*E-f| ≤ _
  have hForm : a*E-f = a*(E-(f+h*(V*f))) - (1-(1+v)*a)*f := by unfold v; ring
  rw [hForm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hOne hf)]
  calc
    _ ≤ |E-(f+h*(V*f))| + (1-(1+v)*a)*f := by
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1) le_rfl
    _ ≤ hyperbolicClockGaussianTaylorBound c*(h*Real.sqrt h) + h^2*(8*((c+1)*c)) := add_le_add hTaylor hKill
    _ ≤ hyperbolicClockGaussianTaylorBound c*(h*Real.sqrt h) +
      (h*Real.sqrt h)*(8*((c+1)*c)) := by
        gcongr
        exact sq_le_mul_sqrt hh hh1
    _ = _ := by unfold hyperbolicClockGaussianStepBound; ring

end SineBetaMom

end
