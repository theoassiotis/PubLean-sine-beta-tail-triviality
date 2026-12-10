module

public import SineBetaMom.CartwrightHarmonicMeasure
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace SineBetaMom

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def halfPlaneToDisk (z : ℂ) : ℂ := (z - I) / (z + I)

private noncomputable def diskToHalfPlane (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

private theorem halfPlaneToDisk_denom_ne {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at he
  linarith

private theorem diskToHalfPlane_denom_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hw
  linarith

private theorem one_sub_norm_sq_halfPlaneToDisk {z : ℂ} (hz : 0 < z.im) :
    1 - ‖halfPlaneToDisk z‖ ^ 2 = 4 * z.im / ‖z + I‖ ^ 2 := by
  have hne := norm_ne_zero_iff.mpr (halfPlaneToDisk_denom_ne hz)
  rw [halfPlaneToDisk, norm_div, div_pow, sub_div' (pow_ne_zero _ hne)]
  congr 1
  rw [one_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, add_zero, sub_zero]
  ring

private theorem norm_halfPlaneToDisk_lt_one {z : ℂ} (hz : 0 < z.im) : ‖halfPlaneToDisk z‖ < 1 := by
  have h := one_sub_norm_sq_halfPlaneToDisk hz
  have hp : 0 < 4 * z.im / ‖z + I‖ ^ 2 := div_pos (by positivity)
    (sq_pos_of_pos (norm_pos_iff.mpr (halfPlaneToDisk_denom_ne hz)))
  nlinarith [norm_nonneg (halfPlaneToDisk z)]

private theorem diskToHalfPlane_im (w : ℂ) :
    (diskToHalfPlane w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [diskToHalfPlane, Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_mul,
    one_mul, zero_add, zero_sub, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  ring

private theorem diskToHalfPlane_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (diskToHalfPlane w).im := by
  rw [diskToHalfPlane_im]
  exact div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr (diskToHalfPlane_denom_ne hw)))

private theorem diskToHalfPlane_halfPlaneToDisk {z : ℂ} (hz : 0 < z.im) :
    diskToHalfPlane (halfPlaneToDisk z) = z := by
  have hA := halfPlaneToDisk_denom_ne hz
  have hB := diskToHalfPlane_denom_ne (norm_halfPlaneToDisk_lt_one hz)
  have hC : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [diskToHalfPlane, halfPlaneToDisk]
  field_simp
  ring

private theorem diskToHalfPlane_zero : diskToHalfPlane 0 = I := by simp [diskToHalfPlane]

private theorem harmonicAt_of_analytic_precomp {v : ℂ → ℝ} {ψ : ℂ → ℂ} {w : ℂ}
    (hψ : AnalyticAt ℂ ψ w) (hv : InnerProductSpace.HarmonicAt v (ψ w)) :
    InnerProductSpace.HarmonicAt (v ∘ ψ) w := by
  have hOpen := InnerProductSpace.isOpen_setOfPred_harmonicAt v
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hv)
  have hV : InnerProductSpace.HarmonicOnNhd v (ball (ψ w) ε) := fun _ hx => he hx
  obtain ⟨V, hVa, hVre⟩ := hV.exists_analyticOnNhd_ball_re_eq
  have hCtr : ψ w ∈ ball (ψ w) ε := mem_ball_self hε
  have hC := ((hVa (ψ w) hCtr).comp hψ).harmonicAt_re
  have hE : (fun z => (V (ψ z)).re) =ᶠ[𝓝 w] v ∘ ψ := by
    filter_upwards [hψ.continuousAt.tendsto.eventually (ball_mem_nhds (ψ w) hε)] with z hz
    exact hVre hz
  exact (InnerProductSpace.harmonicAt_congr_nhds hE).mp hC

private theorem poissonKernel_halfPlaneToDisk_at_one {z : ℂ} (hz : 0 < z.im) :
    poissonKernel 0 (halfPlaneToDisk z) 1 = z.im := by
  have hNe := halfPlaneToDisk_denom_ne hz
  have hE : 1 - halfPlaneToDisk z = 2 * I / (z + I) := by
    rw [halfPlaneToDisk]
    field_simp
    ring
  rw [poissonKernel_def, sub_zero, sub_zero, norm_one, one_pow, one_sub_norm_sq_halfPlaneToDisk hz,
    hE, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, div_pow]
  field_simp [norm_ne_zero_iff.mpr hNe]
  norm_num

private theorem scaled_im (R : ℝ) (z : ℂ) : ((R : ℂ) * z).im = R * z.im := by
  simp [Complex.mul_im]

private theorem tendsto_halfPlaneToDisk_scaled {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => halfPlaneToDisk ((R : ℂ) * z)) atTop (𝓝 1) := by
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hI : Tendsto (fun R : ℝ => ((R⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 (0 : ℂ)) := by
    have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero).mul_const I
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h
  have h := ((tendsto_const_nhds (x := z)).sub hI).div (tendsto_const_nhds.add hI)
    (by simpa only [add_zero] using hz₀)
  rw [sub_zero, add_zero, div_self hz₀] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hNe := halfPlaneToDisk_denom_ne (z := (R : ℂ) * z) (by rw [scaled_im]; exact mul_pos hR hz)
  change (z - ((R⁻¹ : ℝ) : ℂ) * I) / (z + ((R⁻¹ : ℝ) : ℂ) * I) = _
  rw [halfPlaneToDisk, Complex.ofReal_inv]
  have hD : z + (R : ℂ)⁻¹ * I ≠ 0 := by
    intro he
    apply hNe
    have hm := congrArg (fun w : ℂ => (R : ℂ) * w) he
    simpa [mul_add, ← mul_assoc, mul_inv_cancel₀ hRC] using hm
  field_simp [hD, hNe]

private theorem poissonKernel_unit_abs_le {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    |poissonKernel 0 w ζ| ≤ 4 / (1 - ‖w‖ ^ 2) := by
  have h₁ : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have h₂ : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h₃ : 1 - ‖w‖ ≤ ‖ζ - w‖ := by
    simpa only [hζ] using norm_sub_norm_le ζ w
  rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow, abs_of_nonneg (div_nonneg h₂.le (sq_nonneg _))]
  refine (div_le_div_of_nonneg_left h₂.le (sq_pos_of_pos h₁)
    (pow_le_pow_left₀ h₁.le h₃ 2)).trans ?_
  have he : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
  apply (div_le_div_iff₀ (sq_pos_of_pos h₁) h₂).mpr
  rw [he]
  have hP : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
  calc
    _ = (1 - ‖w‖) ^ 2 * (1 + ‖w‖) ^ 2 := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hP (sq_nonneg (1 - ‖w‖))]

private theorem scaled_poissonKernel_abs_le {z ζ : ℂ} (hz : 0 < z.im) (hζ : ‖ζ‖ = 1)
    {R : ℝ} (hR : 1 ≤ R) :
    |poissonKernel 0 (halfPlaneToDisk ((R : ℂ) * z)) ζ / R| ≤ (‖z‖ + 1) ^ 2 / z.im := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hIz : 0 < ((R : ℂ) * z).im := by rw [scaled_im]; exact mul_pos hr hz
  have hN : ‖(R : ℂ) * z + I‖ ≤ R * (‖z‖ + 1) := by
    calc
      _ ≤ ‖(R : ℂ) * z‖ + ‖I‖ := norm_add_le ..
      _ = R * ‖z‖ + 1 := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I]
      _ ≤ _ := by nlinarith
  have hh := poissonKernel_unit_abs_le (norm_halfPlaneToDisk_lt_one hIz) hζ
  rw [one_sub_norm_sq_halfPlaneToDisk hIz, scaled_im] at hh
  have hr' : ‖(R : ℂ) * z + I‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (halfPlaneToDisk_denom_ne hIz))
  rw [abs_div, abs_of_pos hr]
  refine (div_le_div_of_nonneg_right hh hr.le).trans ?_
  have hAlgebra : 4 / (4 * (R * z.im) / ‖(R : ℂ) * z + I‖ ^ 2) / R =
      ‖(R : ℂ) * z + I‖ ^ 2 / (R ^ 2 * z.im) := by
    field_simp [hr.ne', hz.ne', hr']
  rw [hAlgebra]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN 2) (by positivity)).trans_eq ?_
  field_simp [hr.ne', hz.ne']

private theorem tendsto_scaled_poissonKernel {z ζ : ℂ} (hz : 0 < z.im) (hζ : ‖ζ‖ = 1) :
    Tendsto (fun R : ℝ => poissonKernel 0 (halfPlaneToDisk ((R : ℂ) * z)) ζ / R) atTop
      (𝓝 (if ζ = 1 then z.im else 0)) := by
  by_cases h : ζ = 1
  · subst ζ
    rw [ite_eq_left rfl]
    refine (tendsto_const_nhds (x := z.im)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hIZ : 0 < ((R : ℂ) * z).im := by rw [scaled_im]; exact mul_pos hR hz
    rw [poissonKernel_halfPlaneToDisk_at_one hIZ, scaled_im, mul_comm, mul_div_cancel_right₀ _ hR.ne']
  · rw [ite_eq_right h]
    let c := fun R : ℝ => halfPlaneToDisk ((R : ℂ) * z)
    have hc : Tendsto c atTop (𝓝 1) := tendsto_halfPlaneToDisk_scaled hz
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.norm.pow 2)
    have hden := ((tendsto_const_nhds (x := ζ)).sub hc).norm.pow 2
    rw [norm_one, one_pow, sub_self] at hnum
    have hlim := (hnum.div hden (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [zero_div, zero_mul] at hlim
    convert hlim using 1
    funext R
    simp only [poissonKernel_def, sub_zero, hζ, one_pow, c, Pi.div_apply]
    exact div_eq_mul_inv _ _

private theorem harmonicUpperHalfPlane_scaled_ray_limit_aux {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hN : ∀ z : ℂ, 0 < z.im → 0 ≤ v z) (hI : 0 < v I) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun R : ℝ => v ((R : ℂ) * z) / R) atTop (𝓝 (a * z.im)) := by
  let u : ℂ → ℝ := v ∘ diskToHalfPlane
  have hu0 : u 0 = v I := by change v (diskToHalfPlane 0) = _; rw [diskToHalfPlane_zero]
  have hU : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hA : AnalyticAt ℂ diskToHalfPlane w := by
      unfold diskToHalfPlane
      fun_prop (disch := exact diskToHalfPlane_denom_ne hwn)
    exact harmonicAt_of_analytic_precomp hA (hv _ (diskToHalfPlane_im_pos hwn))
  have huN (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ u w :=
    hN _ (diskToHalfPlane_im_pos (by simpa only [mem_ball, dist_zero_right] using hw))
  obtain ⟨ν, hν⟩ := harmonicUnitDisk_eq_poisson_integral hU huN (by rw [hu0]; exact hI)
  let μ := (ν : Measure CartwrightBoundaryCircle)
  let E := (cartwrightCircularPoint 1) ⁻¹' ({1} : Set ℂ)
  have hME : MeasurableSet E := (continuous_cartwrightCircularPoint_fixed 1).measurable (measurableSet_singleton 1)
  let a := v I * μ.real E
  refine ⟨a, mul_nonneg hI.le (by positivity), fun z hz => ?_⟩
  let F (R : ℝ) (t : CartwrightBoundaryCircle) := poissonKernel 0
    (halfPlaneToDisk ((R : ℂ) * z)) (cartwrightCircularPoint 1 t) / R
  let L := E.indicator (fun _ : CartwrightBoundaryCircle => z.im)
  have hζ (t : CartwrightBoundaryCircle) : ‖cartwrightCircularPoint 1 t‖ = 1 := by
    rw [norm_cartwrightCircularPoint, abs_one]
  have hM (R : ℝ) : Measurable (F R) := by
    let c := halfPlaneToDisk ((R : ℂ) * z)
    have h := (continuous_cartwrightCircularPoint_fixed 1).measurable
    simp only [F, poissonKernel_def, sub_zero]
    change Measurable (fun t : CartwrightBoundaryCircle =>
      ((‖cartwrightCircularPoint 1 t‖ ^ 2 - ‖c‖ ^ 2) /
        ‖cartwrightCircularPoint 1 t - c‖ ^ 2) / R)
    fun_prop
  have hD (R : ℝ) (hR : 1 ≤ R) (t : CartwrightBoundaryCircle) :
      ‖F R t‖ ≤ (‖z‖ + 1) ^ 2 / z.im := by
    rw [Real.norm_eq_abs]
    exact scaled_poissonKernel_abs_le hz (hζ t) hR
  have hC (t : CartwrightBoundaryCircle) : Tendsto (fun R => F R t) atTop (𝓝 (L t)) := by
    change Tendsto (fun R => F R t) atTop (𝓝 (if cartwrightCircularPoint 1 t = 1 then z.im else 0))
    exact tendsto_scaled_poissonKernel hz (hζ t)
  have hInt := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := F) (f := L) (fun _ => (‖z‖ + 1) ^ 2 / z.im) (Eventually.of_forall fun R => (hM R).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall (hD R hR))
    (integrable_const _) (Eventually.of_forall hC)
  have hL : (∫ t, L t ∂μ) = μ.real E * z.im := by
    rw [show L = E.indicator (fun _ => z.im) from rfl, integral_indicator hME, setIntegral_const,
      smul_eq_mul]
  rw [hL] at hInt
  have hT := hInt.const_mul (v I)
  rw [← mul_assoc] at hT
  exact hT.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hIm : 0 < ((R : ℂ) * z).im := by rw [scaled_im]; exact mul_pos hR hz
    have hBall : halfPlaneToDisk ((R : ℂ) * z) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]
      exact norm_halfPlaneToDisk_lt_one hIm
    have hEq := hν _ hBall
    change v (diskToHalfPlane (halfPlaneToDisk ((R : ℂ) * z))) = _ at hEq
    rw [diskToHalfPlane_halfPlaneToDisk hIm, hu0] at hEq
    simp only [F, integral_div, ← mul_div_assoc]
    rw [hEq])

/-- A positive harmonic function on the upper half-plane, divided by the
radial scale, tends to a multiple of the imaginary coordinate on each
interior ray. The coefficient is the mass at infinity in its Poisson
representation. -/
theorem harmonicUpperHalfPlane_scaled_ray_limit {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hN : ∀ z : ℂ, 0 < z.im → 0 ≤ v z) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun R : ℝ => v ((R : ℂ) * z) / R) atTop (𝓝 (a * z.im)) := by
  let w : ℂ → ℝ := fun z => v z + 1
  have hw : InnerProductSpace.HarmonicOnNhd w {z : ℂ | 0 < z.im} := fun z hz =>
    (hv z hz).add (InnerProductSpace.harmonicAt_const 1)
  have hWn (z : ℂ) (hz : 0 < z.im) : 0 ≤ w z := add_nonneg (hN z hz) zero_le_one
  have hWi : 0 < w I := by
    have h := hN I (by simp)
    dsimp [w]
    linarith
  obtain ⟨a, ha, hLim⟩ := harmonicUpperHalfPlane_scaled_ray_limit_aux hw hWn hWi
  refine ⟨a, ha, fun z hz => ?_⟩
  simpa only [sub_zero] using ((hLim z hz).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))).congr
    (fun R => by dsimp [w]; rw [add_div, one_div, add_sub_cancel_right])

/-- Krein's harmonic majorant implies the interior ray asymptotic for the
log modulus of an analytic function with no upper-half-plane zeros. -/
theorem logNorm_scaled_ray_limit_of_harmonicMajorant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hF : ∀ z : ℂ, 0 < z.im → f z ≠ 0) {m : ℂ → ℝ}
    (hM : InnerProductSpace.HarmonicOnNhd m {z : ℂ | 0 < z.im})
    (hPos : ∀ z : ℂ, 0 < z.im → 0 ≤ m z) (hMaj : ∀ z : ℂ, 0 < z.im → Real.log ‖f z‖ ≤ m z) :
    ∃ a : ℝ, ∀ z : ℂ, 0 < z.im →
      Tendsto (fun R : ℝ => Real.log ‖f ((R : ℂ) * z)‖ / R) atTop (𝓝 (a * z.im)) := by
  let F : ℂ → ℝ := fun z => Real.log ‖f z‖
  let g : ℂ → ℝ := m - F
  have hH : InnerProductSpace.HarmonicOnNhd F {z : ℂ | 0 < z.im} := fun z hz =>
    (hf.analyticAt z).harmonicAt_log_norm (hF z hz)
  have hg : InnerProductSpace.HarmonicOnNhd g {z : ℂ | 0 < z.im} := hM.sub hH
  have hPosG (z : ℂ) (hz : 0 < z.im) : 0 ≤ g z := sub_nonneg.mpr (hMaj z hz)
  obtain ⟨a, _, ha⟩ := harmonicUpperHalfPlane_scaled_ray_limit hM hPos
  obtain ⟨b, _, hb⟩ := harmonicUpperHalfPlane_scaled_ray_limit hg hPosG
  refine ⟨a - b, fun z hz => ?_⟩
  rw [sub_mul]
  exact ((ha z hz).sub (hb z hz)).congr fun R => by
    change m ((R : ℂ) * z) / R - (m ((R : ℂ) * z) - F ((R : ℂ) * z)) / R = _
    rw [sub_div, sub_sub_cancel]

/-- The real-line Poisson kernel with the boundary-measure weight at the
Cayley basepoint i absorbed into the kernel. -/
noncomputable def cartwrightWeightedPoissonKernel (z : ℂ) (t : ℝ) : ℝ :=
  (1 + t ^ 2) * z.im / ‖z - (t : ℂ)‖ ^ 2

theorem cartwrightWeightedPoissonKernel_nonneg {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    0 ≤ cartwrightWeightedPoissonKernel z t :=
  div_nonneg (mul_nonneg (by positivity) hz) (sq_nonneg _)

theorem measurable_cartwrightWeightedPoissonKernel :
    Measurable (fun p : ℂ × ℝ => cartwrightWeightedPoissonKernel p.1 p.2) := by
  unfold cartwrightWeightedPoissonKernel
  fun_prop

private theorem diskToHalfPlane_on_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    diskToHalfPlane ζ = ((diskToHalfPlane ζ).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, diskToHalfPlane_im, hζ]
    simp

private theorem poissonKernel_cayley_on_circle {z ζ : ℂ} (hz : 0 < z.im) (hζ : ‖ζ‖ = 1) (h : ζ ≠ 1) :
    poissonKernel 0 (halfPlaneToDisk z) ζ =
      cartwrightWeightedPoissonKernel z (diskToHalfPlane ζ).re := by
  let t := (diskToHalfPlane ζ).re
  have hReal : diskToHalfPlane ζ = (t : ℂ) := diskToHalfPlane_on_circle hζ
  have hNe := halfPlaneToDisk_denom_ne hz
  have hζp : ζ - 1 ≠ 0 := sub_ne_zero.mpr h
  have hζm : 1 - ζ ≠ 0 := sub_ne_zero.mpr h.symm
  have hE : ζ - halfPlaneToDisk z = (ζ - 1) * (z - (t : ℂ)) / (z + I) := by
    rw [← hReal, diskToHalfPlane, halfPlaneToDisk]
    field_simp
    ring
  have hI : (t : ℂ) + I = (2 : ℂ) * I / (1 - ζ) := by
    rw [← hReal, diskToHalfPlane]
    field_simp
    ring
  have hζNorm : ‖ζ - 1‖ ^ 2 * (1 + t ^ 2) = 4 := by
    have hNorm := congrArg (fun u : ℂ => ‖u‖ ^ 2) hI
    have hTN : ‖(t : ℂ) + I‖ ^ 2 = 1 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    rw [hTN, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, div_pow] at hNorm
    rw [norm_sub_rev 1 ζ] at hNorm
    nlinarith [(eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζp))).mp hNorm]
  have hZT : z - (t : ℂ) ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.ofReal_im] at hIm
    exact hz.ne' hIm
  simp only [poissonKernel_def, sub_zero, hζ, one_pow, one_sub_norm_sq_halfPlaneToDisk hz,
    hE, norm_div, norm_mul, div_pow, mul_pow]
  change (4 * z.im / ‖z + I‖ ^ 2) / (‖ζ - 1‖ ^ 2 * ‖z - (t : ℂ)‖ ^ 2 / ‖z + I‖ ^ 2) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hNe)), cartwrightWeightedPoissonKernel]
  change 4 * z.im / (‖ζ - 1‖ ^ 2 * ‖z - (t : ℂ)‖ ^ 2) = (1 + t ^ 2) * z.im / ‖z - (t : ℂ)‖ ^ 2
  rw [← hζNorm]
  field_simp

/-- A nonnegative harmonic function on the upper half-plane has a weighted
real Poisson representation. The linear term accounts for the boundary
atom at infinity. -/
theorem harmonicUpperHalfPlane_eq_weightedPoisson {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hN : ∀ z : ℂ, 0 < z.im → 0 ≤ v z) (hI : 0 < v I) :
    ∃ (a : ℝ) (μ : Measure ℝ), 0 ≤ a ∧ IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → Integrable (cartwrightWeightedPoissonKernel z) μ ∧
        v z = a * z.im + v I * ∫ t, cartwrightWeightedPoissonKernel z t ∂μ := by
  let u : ℂ → ℝ := v ∘ diskToHalfPlane
  have hu0 : u 0 = v I := by change v (diskToHalfPlane 0) = _; rw [diskToHalfPlane_zero]
  have hU : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1) := by
    intro w hw
    have hwn : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hA : AnalyticAt ℂ diskToHalfPlane w := by
      unfold diskToHalfPlane
      fun_prop (disch := exact diskToHalfPlane_denom_ne hwn)
    exact harmonicAt_of_analytic_precomp hA (hv _ (diskToHalfPlane_im_pos hwn))
  have huN (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ u w :=
    hN _ (diskToHalfPlane_im_pos (by simpa only [mem_ball, dist_zero_right] using hw))
  obtain ⟨ν, hν⟩ := harmonicUnitDisk_eq_poisson_integral hU huN (by rw [hu0]; exact hI)
  let ν₀ := (ν : Measure CartwrightBoundaryCircle)
  let ζ := cartwrightCircularPoint 1
  let E := ζ ⁻¹' ({1} : Set ℂ)
  let τ := fun t => (diskToHalfPlane (ζ t)).re
  let μ := (ν₀.restrict Eᶜ).map τ
  let a := v I * ν₀.real E
  have hζ : Continuous ζ := continuous_cartwrightCircularPoint_fixed 1
  have hτ : Measurable τ := by dsimp [τ, diskToHalfPlane]; fun_prop
  have hM : MeasurableSet E := hζ.measurable (measurableSet_singleton 1)
  have hμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  refine ⟨a, μ, mul_nonneg hI.le (by positivity), hμ, fun z hz => ?_⟩
  let K : CartwrightBoundaryCircle → ℝ := poissonKernel 0 (halfPlaneToDisk z) ∘ ζ
  let L := cartwrightWeightedPoissonKernel z
  have hNorm (t : CartwrightBoundaryCircle) : ‖ζ t‖ = 1 := by
    simp [ζ, norm_cartwrightCircularPoint]
  have hDisk := norm_halfPlaneToDisk_lt_one hz
  have hK : Continuous K := by
    have hDen (t : CartwrightBoundaryCircle) : ζ t - halfPlaneToDisk z ≠ 0 := by
      intro h
      have hE := congrArg norm (sub_eq_zero.mp h)
      rw [hNorm] at hE
      exact hDisk.ne' hE
    change Continuous (fun t => poissonKernel 0 (halfPlaneToDisk z) (ζ t))
    simp only [poissonKernel_def, sub_zero]
    exact ((hζ.norm.pow 2).sub continuous_const).div
      ((hζ.sub continuous_const).norm.pow 2) fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (hDen t))
  have hI₀ : Integrable K ν₀ := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAE : K =ᵐ[ν₀.restrict Eᶜ] L ∘ τ := by
    filter_upwards [ae_restrict_mem hM.compl] with t ht
    exact poissonKernel_cayley_on_circle hz (hNorm t) (show ζ t ≠ 1 from ht)
  have hComp := hI₀.integrableOn.congr hAE
  have hLM : Measurable L :=
    measurable_cartwrightWeightedPoissonKernel.comp (measurable_const.prodMk measurable_id)
  have hInt : Integrable L μ := (integrable_map_measure hLM.aestronglyMeasurable hτ.aemeasurable).mpr hComp
  refine ⟨hInt, ?_⟩
  have hAtom : (∫ t in E, K t ∂ν₀) = ν₀.real E * z.im := by
    calc
      _ = ∫ _ : CartwrightBoundaryCircle in E, z.im ∂ν₀ := by
        apply setIntegral_congr_fun hM
        intro t ht
        change ζ t = 1 at ht
        simp only [K, Function.comp_apply, ht]
        exact poissonKernel_halfPlaneToDisk_at_one hz
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hRest : (∫ t in Eᶜ, K t ∂ν₀) = ∫ t, L t ∂μ := by
    rw [show μ = _ from rfl, integral_map hτ.aemeasurable hLM.aestronglyMeasurable]
    exact integral_congr_ae hAE
  have hDiskPoint : halfPlaneToDisk z ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball, dist_zero_right]
  have hRep := hν (halfPlaneToDisk z) hDiskPoint
  change v (diskToHalfPlane (halfPlaneToDisk z)) = u 0 * ∫ t, K t ∂ν₀ at hRep
  rw [diskToHalfPlane_halfPlaneToDisk hz, hu0, ← integral_add_compl hM hI₀, hAtom, hRest] at hRep
  rw [hRep, mul_add, mul_assoc]

end SineBetaMom

end
