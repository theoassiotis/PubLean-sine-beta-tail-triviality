module

public import SineBetaMom.CartwrightAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace SineBetaMom

private theorem circleAverage_zero_of_odd {g : ℂ → ℝ} (hg : Function.Odd g) (R : ℝ) :
    Real.circleAverage g 0 R = 0 := by
  have h := Real.circleAverage_neg_radius (f := g) (c := (0 : ℂ)) (R := R)
  have hCircle (t : ℝ) : circleMap (0 : ℂ) (-R) t = -circleMap (0 : ℂ) R t := by
    simp [circleMap]
  have hN : Real.circleAverage g 0 (-R) = -Real.circleAverage g 0 R := by
    unfold Real.circleAverage
    have hG (t : ℝ) : g (circleMap 0 (-R) t) = -g (circleMap 0 R t) := by rw [hCircle, hg]
    simp_rw [hG]
    rw [intervalIntegral.integral_neg, smul_neg]
  linarith

private theorem continuousOn_two_div_on_sphere {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun z : ℂ => 2 / z) (sphere (0 : ℂ) |R|) := by
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro z hz
  have h := mem_sphere.mp hz
  rintro rfl
  rw [dist_self, abs_of_pos hR] at h
  exact hR.ne h

/-- Real-valued form of the differentiated boundary average. -/
theorem cartwrightBoundaryCoefficient_eq_real_average {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    cartwrightBoundaryCoefficient f R =
      Real.circleAverage (fun z => (2 / z).re * Real.log ‖f z‖) 0 R := by
  have hI : CircleIntegrable (fun z : ℂ => Real.log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)
  have hIC : CircleIntegrable (fun z : ℂ => (Real.log ‖f z‖ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hI ⊢
    exact Complex.ofRealCLM.integrable_comp hI
  have hM := hIC.continuousOn_smul (continuousOn_two_div_on_sphere hR)
  unfold cartwrightBoundaryCoefficient
  change (Complex.reCLM (Real.circleAverage ((fun z : ℂ => 2 / z) •
    (fun z : ℂ => (Real.log ‖f z‖ : ℂ))) 0 R)) = _
  rw [← Complex.reCLM.circleAverage_comp_comm hM]
  congr 1
  funext z
  simp [smul_eq_mul, Complex.mul_re]

/-- A Cartwright indicator of the form `σ |Im z|` contributes zero to the
real first Fourier coefficient. The normalized L¹ remainder controls it. -/
theorem abs_cartwrightBoundaryCoefficient_le_indicator_error {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (σ : ℝ) {R : ℝ} (hR : 0 < R) :
    |cartwrightBoundaryCoefficient f R| ≤ 2 * Real.circleAverage
      (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R := by
  let d : ℂ → ℝ := fun z => Real.log ‖f z‖ - σ * |z.im|
  let a : ℂ → ℝ := fun z => (2 / z).re
  let p : ℂ → ℝ := fun z => σ * |z.im|
  have ha : ContinuousOn a (sphere (0 : ℂ) |R|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_two_div_on_sphere hR)
  have hp : Continuous p := by unfold p; fun_prop
  have hL : CircleIntegrable (fun z : ℂ => Real.log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)
  have hCircle : Continuous (circleMap 0 R) := continuous_circleMap 0 R
  have hIp : CircleIntegrable p 0 R := (hp.comp hCircle).intervalIntegrable 0 _
  have hMa : CircleIntegrable (fun z => a z * Real.log ‖f z‖) 0 R :=
    hL.continuousOn_smul ha
  have hMp : CircleIntegrable (fun z => a z * p z) 0 R := hIp.continuousOn_smul ha
  have hMd : CircleIntegrable (fun z => a z * d z) 0 R := (hL.sub hIp).continuousOn_smul ha
  have hOdd : Function.Odd (fun z => a z * p z) := by
    intro z
    simp [a, p, div_neg]
  have hEq : cartwrightBoundaryCoefficient f R = Real.circleAverage (fun z => a z * d z) 0 R := by
    rw [cartwrightBoundaryCoefficient_eq_real_average hf hR]
    have h := Real.circleAverage_fun_sub hMa hMp
    rw [circleAverage_zero_of_odd hOdd R, sub_zero] at h
    rw [← h]
    congr 1
    funext z
    unfold d p
    ring
  rw [hEq]
  refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
  have hInt : CircleIntegrable (fun z => (2 : ℝ) * (|d z| / R)) 0 R :=
    ((hL.sub hIp).abs.div_const _).const_mul _
  rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
  apply Real.circleAverage_mono hMd.abs hInt
  intro z hz
  change |a z * d z| ≤ 2 * (|d z| / R)
  have hZ : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right, abs_of_pos hR] using hz
  have hAn : |a z| ≤ 2 / R := by
    dsimp [a]
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_div, hZ, Complex.norm_ofNat]
  rw [abs_mul, ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hAn (abs_nonneg _)

/-- Levin's `σ |sin θ|` indicator asymptotic, in circle-averaged L¹ form,
implies the vanishing first coefficient used by the reciprocal sum. -/
theorem tendsto_cartwrightBoundaryCoefficient_of_indicator_error {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (σ : ℝ) {l : Filter ℝ} (hR : ∀ᶠ R in l, 0 < R)
    (hError : Tendsto (fun R => Real.circleAverage (fun z =>
      abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R) l (𝓝 0)) :
    Tendsto (cartwrightBoundaryCoefficient f) l (𝓝 0) := by
  have hB : ∀ᶠ R in l, ‖cartwrightBoundaryCoefficient f R‖ ≤ 2 * Real.circleAverage (fun z =>
      abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R := by
    filter_upwards [hR] with R hR
    rw [Real.norm_eq_abs]
    exact abs_cartwrightBoundaryCoefficient_le_indicator_error hf σ hR
  exact squeeze_zero_norm' hB (by simpa only [mul_zero] using hError.const_mul 2)

end SineBetaMom

end
