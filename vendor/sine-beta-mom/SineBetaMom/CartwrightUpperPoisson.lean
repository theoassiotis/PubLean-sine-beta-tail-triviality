module

public import SineBetaMom.SecularCartwright
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The Schwarz kernel with the factor for the weighted real-line integral. -/
noncomputable def upperSchwarzKernel (z : ℂ) (t : ℝ) : ℂ :=
  z + (1 + z ^ 2) / ((t : ℂ) - z)

private theorem im_le_norm_real_sub {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    z.im ≤ ‖(t : ℂ) - z‖ := by
  have h := Complex.abs_im_le_norm ((t : ℂ) - z)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
  exact h

private theorem real_sub_ne_of_im_pos {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    (t : ℂ) - z ≠ 0 :=
  norm_ne_zero_iff.mp ((im_le_norm_real_sub hz t).trans_lt' hz).ne'

private theorem upperSchwarzKernel_norm_le {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    ‖upperSchwarzKernel z t‖ ≤ ‖z‖ + (1 + ‖z‖ ^ 2) / z.im := by
  refine (norm_add_le _ _).trans ?_
  apply add_le_add le_rfl
  rw [norm_div]
  have hA : ‖(1 : ℂ) + z ^ 2‖ ≤ 1 + ‖z‖ ^ 2 := by
    have h := norm_add_le (1 : ℂ) (z ^ 2)
    simpa [pow_two, norm_mul] using h
  exact div_le_div₀ (by positivity) hA hz (im_le_norm_real_sub hz t)

private noncomputable def upperSchwarzKernelDerivative (z : ℂ) (t : ℝ) : ℂ :=
  (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2

private theorem hasDerivAt_upperSchwarzKernel {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    HasDerivAt (upperSchwarzKernel · t) (upperSchwarzKernelDerivative z t) z := by
  have h₀ := real_sub_ne_of_im_pos hz t
  have hZ := hasDerivAt_id' z
  have h := hZ.add (((hZ.pow 2).const_add (1 : ℂ)).div (hZ.const_sub (t : ℂ)) h₀)
  unfold upperSchwarzKernel
  convert h using 1
  rw [upperSchwarzKernelDerivative]
  field_simp
  simp only [Pi.pow_apply]
  ring

private theorem upperSchwarzKernelDerivative_norm_le {z : ℂ} (t : ℝ)
    {a b : ℝ} (ha : 0 < a) (haZ : a ≤ ‖(t : ℂ) - z‖) (hZb : ‖z‖ ≤ b) :
    ‖upperSchwarzKernelDerivative z t‖ ≤ (1 + (b + 1) / a) ^ 2 := by
  let d := ‖(t : ℂ) - z‖
  have hd : a ≤ d := haZ
  have hd₀ : 0 < d := ha.trans_le hd
  have hb : 0 ≤ b := (norm_nonneg z).trans hZb
  have ht : |t| ≤ d + b := by
    have h := norm_add_le ((t : ℂ) - z) z
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (add_le_add le_rfl hZb)
  have hNum : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ ≤ (|t| + 1) ^ 2 := by
    have h := norm_add_le (1 : ℂ) ((t : ℂ) ^ 2)
    rw [norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [abs_nonneg t])
  have hRatio : (|t| + 1) / d ≤ 1 + (b + 1) / a := by
    calc
      _ ≤ (d + (b + 1)) / d := div_le_div_of_nonneg_right (by linarith) hd₀.le
      _ = 1 + (b + 1) / d := by rw [add_div, div_self hd₀.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) ha hd)
  rw [upperSchwarzKernelDerivative, norm_div, norm_pow]
  change ‖(1 : ℂ) + (t : ℂ) ^ 2‖ / d ^ 2 ≤ _
  exact (div_le_div_of_nonneg_right hNum (sq_nonneg d)).trans
    (by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hRatio 2)

private theorem integrable_upperSchwarzKernel_mul_weight {W : ℝ → ℝ} (hW : Integrable W)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t => (W t : ℂ) * upperSchwarzKernel z t) := by
  have hK : Measurable (upperSchwarzKernel z) := by unfold upperSchwarzKernel; fun_prop
  have hF := (Complex.continuous_ofReal.measurable.aestronglyMeasurable.comp_aemeasurable hW.aemeasurable).mul
    hK.aestronglyMeasurable
  have hB := hW.norm.const_mul (‖z‖ + (1 + ‖z‖ ^ 2) / z.im)
  refine hB.mono' hF (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (upperSchwarzKernel_norm_le hz t) (norm_nonneg _)

/-- Holomorphic Schwarz integral in the upper half-plane. An integrable
weight represents boundary data after division by one plus the square. -/
noncomputable def cartwrightUpperSchwarz (W : ℝ → ℝ) (z : ℂ) : ℂ :=
  (-I / (Real.pi : ℂ)) * ∫ t : ℝ, (W t : ℂ) * upperSchwarzKernel z t

theorem analyticAt_cartwrightUpperSchwarz {W : ℝ → ℝ} (hW : Integrable W)
    {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (cartwrightUpperSchwarz W) z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.im}) ?_ ((Complex.isOpen_im_gt 0).mem_nhds hz)
  intro w hw
  have hw' : 0 < w.im := hw
  let a := w.im / 2
  let b := ‖w‖ + a
  have ha : 0 < a := half_pos hw'
  let F (v : ℂ) (t : ℝ) := (W t : ℂ) * upperSchwarzKernel v t
  let G (v : ℂ) (t : ℝ) := (W t : ℂ) * upperSchwarzKernelDerivative v t
  have hLocal (v : ℂ) (hv : v ∈ ball w a) : 0 < v.im ∧ a ≤ v.im ∧ ‖v‖ ≤ b := by
    have hV := mem_ball.mp hv
    rw [dist_eq_norm] at hV
    have hI := Complex.abs_im_le_norm (v - w)
    rw [Complex.sub_im] at hI
    have hL : a ≤ v.im := by
      have h' := (abs_lt.mp (hI.trans_lt hV)).1
      dsimp [a] at h' ⊢
      linarith
    have hN : ‖v‖ ≤ ‖w‖ + a := by
      have h' := norm_add_le (v - w) w
      rw [sub_add_cancel] at h'
      linarith
    exact ⟨ha.trans_le hL, hL, hN⟩
  have hF (v : ℂ) : AEStronglyMeasurable (F v) volume :=
    (Complex.continuous_ofReal.measurable.aestronglyMeasurable.comp_aemeasurable hW.aemeasurable).mul
      (show Measurable (upperSchwarzKernel v) from by unfold upperSchwarzKernel; fun_prop).aestronglyMeasurable
  have hG (v : ℂ) : AEStronglyMeasurable (G v) volume :=
    (Complex.continuous_ofReal.measurable.aestronglyMeasurable.comp_aemeasurable hW.aemeasurable).mul
      (show Measurable (upperSchwarzKernelDerivative v) from by unfold upperSchwarzKernelDerivative; fun_prop).aestronglyMeasurable
  have hB : Integrable (fun t : ℝ => (1 + (b + 1) / a) ^ 2 * ‖W t‖) := hW.norm.const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (ball_mem_nhds w ha) (Eventually.of_forall hF) (integrable_upperSchwarzKernel_mul_weight hW hw') (hG w)
    (Eventually.of_forall fun t v hv => by
      obtain ⟨hvp, hva, hvb⟩ := hLocal v hv
      rw [show G v t = (W t : ℂ) * upperSchwarzKernelDerivative v t from rfl, norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (upperSchwarzKernelDerivative_norm_le t ha (hva.trans (im_le_norm_real_sub hvp t)) hvb) (norm_nonneg _))
    hB (Eventually.of_forall fun t v hv => (hasDerivAt_upperSchwarzKernel (hLocal v hv).1 t).const_mul _)
  unfold cartwrightUpperSchwarz
  exact (h.2.const_mul (-I / (Real.pi : ℂ))).differentiableAt.differentiableWithinAt

private theorem upperSchwarzKernel_im {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    (upperSchwarzKernel z t).im = (1 + t ^ 2) * z.im / ‖(t : ℂ) - z‖ ^ 2 := by
  have hne : normSq ((t : ℂ) - z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (real_sub_ne_of_im_pos hz t))
  rw [upperSchwarzKernel, Complex.add_im, Complex.div_im, ← Complex.normSq_eq_norm_sq]
  field_simp [hne]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_sub, Complex.add_im, Complex.one_re, Complex.one_im, zero_add, pow_two,
    Complex.mul_re, Complex.mul_im]
  ring

/-- The real part of the Schwarz integral is the usual positive Poisson
kernel applied to the unweighted boundary values. -/
theorem cartwrightUpperSchwarz_re {W : ℝ → ℝ} (hW : Integrable W)
    {z : ℂ} (hz : 0 < z.im) :
    (cartwrightUpperSchwarz W z).re =
      ∫ t : ℝ, (W t * (1 + t ^ 2)) * (z.im / (Real.pi * ‖(t : ℂ) - z‖ ^ 2)) := by
  let F : ℝ → ℂ := fun t => (W t : ℂ) * upperSchwarzKernel z t
  have hF : Integrable F := integrable_upperSchwarzKernel_mul_weight hW hz
  change ((-I / (Real.pi : ℂ)) * ∫ t, F t).re = _
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
  rw [show (∫ t, F t).im = ∫ t, (F t).im from (Complex.imCLM.integral_comp_comm hF).symm,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  change (((W t : ℝ) : ℂ) * upperSchwarzKernel z t).im / Real.pi = _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, upperSchwarzKernel_im hz]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The upper-half-plane Poisson density with respect to real Lebesgue measure. -/
noncomputable def upperPoissonKernel (z : ℂ) (t : ℝ) : ℝ :=
  z.im / (Real.pi * ‖(t : ℂ) - z‖ ^ 2)

theorem upperPoissonKernel_nonneg {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    0 ≤ upperPoissonKernel z t := by unfold upperPoissonKernel; positivity

theorem integrable_weighted_upperPoissonKernel {W : ℝ → ℝ} (hW : Integrable W)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t => (W t * (1 + t ^ 2)) * upperPoissonKernel z t) := by
  let F : ℝ → ℂ := fun t => (W t : ℂ) * upperSchwarzKernel z t
  have hF : Integrable F := integrable_upperSchwarzKernel_mul_weight hW hz
  have hI : Integrable (fun t => (F t).im / Real.pi) :=
    (Complex.imCLM.integrable_comp hF).div_const _
  apply hI.congr
  filter_upwards with t
  rw [show F t = (W t : ℂ) * upperSchwarzKernel z t from rfl, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, upperSchwarzKernel_im hz, upperPoissonKernel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integrable_upperPoissonKernel {z : ℂ} (hz : 0 < z.im) : Integrable (upperPoissonKernel z) := by
  have h := integrable_weighted_upperPoissonKernel integrable_inv_one_add_sq hz
  exact h.congr (Eventually.of_forall fun t => by
    change ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)) * upperPoissonKernel z t = _
    rw [inv_mul_cancel₀ (by positivity), one_mul])

theorem integral_upperPoissonKernel_eq_one {z : ℂ} (hz : 0 < z.im) :
    (∫ t, upperPoissonKernel z t) = 1 := by
  let g : ℝ → ℝ := fun s => (1 + s ^ 2)⁻¹
  let y := z.im
  have hy : 0 < y := hz
  have hK (t : ℝ) : upperPoissonKernel z t = (Real.pi * y)⁻¹ * g (y⁻¹ * (t - z.re)) := by
    have hN : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, y, Complex.sub_re, Complex.sub_im]
      ring
    have hDen : (t - z.re) ^ 2 + y ^ 2 ≠ 0 := by positivity
    rw [upperPoissonKernel, hN]
    change y / (Real.pi * ((t - z.re) ^ 2 + y ^ 2)) = _
    unfold g
    field_simp [hDen, hy.ne', Real.pi_ne_zero]
    ring
  simp_rw [hK]
  rw [integral_const_mul, show (∫ t : ℝ, g (y⁻¹ * (t - z.re))) = ∫ t : ℝ, g (y⁻¹ * t) from
    integral_add_right_eq_self (fun t => g (y⁻¹ * t)) (-z.re), Measure.integral_comp_inv_mul_left,
    show ∫ t, g t = Real.pi from integral_univ_inv_one_add_sq,
    abs_of_pos hy, smul_eq_mul]
  field_simp [hy.ne', Real.pi_ne_zero]

/-- The weighted positive real log modulus of a Cartwright function is
Lebesgue integrable. -/
theorem integrable_cartwrightLogWeight {f : ℂ → ℂ} (hf : IsCartwright f) :
    Integrable (fun t : ℝ => Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) := by
  have hC : Continuous (fun t : ℝ => Real.posLog ‖f (t : ℂ)‖) :=
    Real.continuous_posLog.comp ((hf.1.continuous.comp Complex.continuous_ofReal).norm)
  have hW : Continuous (fun t : ℝ => Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) :=
    hC.div (by fun_prop) (by intro t; positivity)
  exact ⟨hW.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t =>
    div_nonneg Real.posLog_nonneg (by positivity))).mpr hf.2.2⟩

/-- The nonnegative harmonic Poisson integral of the Cartwright boundary
data log-plus of the norm. -/
noncomputable def cartwrightLogPoisson (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (cartwrightUpperSchwarz (fun t => Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) z).re

theorem harmonicOnNhd_cartwrightLogPoisson {f : ℂ → ℂ} (hf : IsCartwright f) :
    InnerProductSpace.HarmonicOnNhd (cartwrightLogPoisson f) {z : ℂ | 0 < z.im} :=
  fun _ hz => (analyticAt_cartwrightUpperSchwarz (integrable_cartwrightLogWeight hf) hz).harmonicAt_re

theorem cartwrightLogPoisson_eq_integral {f : ℂ → ℂ} (hf : IsCartwright f)
    {z : ℂ} (hz : 0 < z.im) :
    cartwrightLogPoisson f z = ∫ t : ℝ, Real.posLog ‖f (t : ℂ)‖ * upperPoissonKernel z t := by
  rw [cartwrightLogPoisson, cartwrightUpperSchwarz_re (integrable_cartwrightLogWeight hf) hz]
  apply integral_congr_ae
  filter_upwards with t
  rw [div_mul_cancel₀ _ (by positivity), upperPoissonKernel]

theorem cartwrightLogPoisson_nonneg {f : ℂ → ℂ} (hf : IsCartwright f) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ cartwrightLogPoisson f z := by
  rw [cartwrightLogPoisson_eq_integral hf hz]
  exact integral_nonneg (fun t => mul_nonneg Real.posLog_nonneg (upperPoissonKernel_nonneg hz t))

private theorem weighted_upperPoissonKernel_le {z : ℂ} (hz : 0 < z.im) (t : ℝ) {a b : ℝ}
    (ha : 0 < a) (hD : a ≤ ‖(t : ℂ) - z‖) (hB : ‖z‖ ≤ b) :
    (1 + t ^ 2) * upperPoissonKernel z t ≤ ((1 + (b + 1) / a) ^ 2 / Real.pi) * z.im := by
  have h := upperSchwarzKernelDerivative_norm_le t ha hD hB
  have hN : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [upperSchwarzKernelDerivative, norm_div, hN, norm_pow] at h
  unfold upperPoissonKernel
  calc
    (1 + t ^ 2) * (z.im / (Real.pi * ‖(t : ℂ) - z‖ ^ 2)) =
      ((1 + t ^ 2) / ‖(t : ℂ) - z‖ ^ 2) * (z.im / Real.pi) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ * (z.im / Real.pi) := mul_le_mul_of_nonneg_right h (div_nonneg hz.le Real.pi_pos.le)
    _ = _ := by ring

/-- Boundary convergence of the positive log Poisson integral at every real
point. The near integral uses continuity of log-plus, and the far integral
is bounded by the imaginary height times the weighted absolute integral. -/
theorem tendsto_cartwrightLogPoisson_ofReal {f : ℂ → ℂ} (hf : IsCartwright f) (x : ℝ) :
    Tendsto (cartwrightLogPoisson f) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (Real.posLog ‖f (x : ℂ)‖)) := by
  let φ : ℝ → ℝ := fun t => Real.posLog ‖f (t : ℂ)‖
  let W : ℝ → ℝ := fun t => φ t / (1 + t ^ 2)
  let V : ℝ → ℝ := fun t => W t + φ x * (1 + t ^ 2)⁻¹
  have hφ : Continuous φ := Real.continuous_posLog.comp
    ((hf.1.continuous.comp Complex.continuous_ofReal).norm)
  have hφ₀ (t : ℝ) : 0 ≤ φ t := Real.posLog_nonneg
  have hW : Integrable W := integrable_cartwrightLogWeight hf
  have hV : Integrable V := hW.add (integrable_inv_one_add_sq.const_mul (φ x))
  have hV₀ (t : ℝ) : 0 ≤ V t := add_nonneg (div_nonneg (hφ₀ t) (by positivity))
    (mul_nonneg (hφ₀ x) (by positivity))
  have hV_eq (t : ℝ) : V t * (1 + t ^ 2) = φ t + φ x := by
    dsimp [V, W]
    rw [add_mul, div_mul_cancel₀ _ (by positivity), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := x)) (ε / 3) (by positivity)
  let b := |x| + 1
  let C := (1 + (b + 1) / (δ / 2)) ^ 2 / Real.pi
  let M := C * ∫ t, V t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := mul_nonneg hC (integral_nonneg hV₀)
  let η := min 1 (min (δ / 2) (ε / (3 * (M + 1))))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (half_pos hδ) (div_pos hε (by positivity)))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hηδ : η ≤ δ / 2 := (min_le_right ..).trans (min_le_left ..)
  have hηM : η ≤ ε / (3 * (M + 1)) := (min_le_right ..).trans (min_le_right ..)
  have hNear : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), z ∈ ball (x : ℂ) η :=
    (show ∀ᶠ z in 𝓝 (x : ℂ), z ∈ ball (x : ℂ) η from ball_mem_nhds (x : ℂ) hη).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hNear] with z hz hzNear
  have hzPos : 0 < z.im := hz
  have hzN : ‖z - (x : ℂ)‖ < η := by simpa only [mem_ball, dist_eq_norm] using hzNear
  have hzIm : z.im < η := by
    have h := Complex.abs_im_le_norm (z - (x : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hzPos] at h
    exact h.trans_lt hzN
  have hzRe : |z.re - x| < δ / 2 := by
    have h := Complex.abs_re_le_norm (z - (x : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact (h.trans_lt hzN).trans_le hηδ
  have hzB : ‖z‖ ≤ b := by
    have h := norm_add_le (z - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (add_le_add (hzN.le.trans hη₁) le_rfl |>.trans_eq (add_comm _ _))
  let K := upperPoissonKernel z
  have hK (t : ℝ) : 0 ≤ K t := upperPoissonKernel_nonneg hzPos t
  have hIntK : Integrable K := integrable_upperPoissonKernel hzPos
  have hMass : ∫ t : ℝ, K t = 1 := integral_upperPoissonKernel_eq_one hzPos
  have hIntφ : Integrable (fun t : ℝ => φ t * K t) :=
    (integrable_weighted_upperPoissonKernel hW hzPos).congr (Eventually.of_forall fun t => by
      change (φ t / (1 + t ^ 2) * (1 + t ^ 2)) * K t = _
      rw [div_mul_cancel₀ _ (by positivity)])
  have hIntX : Integrable (fun t : ℝ => φ x * K t) := hIntK.const_mul _
  have hIntDiff : Integrable (fun t : ℝ => (φ t - φ x) * K t) := (hIntφ.sub hIntX).congr
    (Eventually.of_forall fun t => (sub_mul (φ t) (φ x) (K t)).symm)
  have hBnd (t : ℝ) : ‖(φ t - φ x) * K t‖ ≤ (ε / 3) * K t + (C * z.im) * V t := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK t)]
    have hNonneg : 0 ≤ (C * z.im) * V t := mul_nonneg (mul_nonneg hC hzPos.le) (hV₀ t)
    by_cases ht : |t - x| < δ
    · have h := hClose (show dist t x < δ from by simpa only [Real.dist_eq] using ht)
      rw [Real.dist_eq] at h
      exact (mul_le_mul_of_nonneg_right h.le (hK t)).trans (le_add_of_nonneg_right hNonneg)
    · have hTogether : |t - x| ≤ |t - z.re| + |z.re - x| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (t - z.re) (z.re - x)
      have hFar : δ / 2 ≤ |t - z.re| := by linarith [le_of_not_gt ht]
      have hD : δ / 2 ≤ ‖(t : ℂ) - z‖ := hFar.trans (by
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((t : ℂ) - z))
      have h := weighted_upperPoissonKernel_le hzPos t (half_pos hδ) hD hzB
      have hφS : |φ t - φ x| ≤ φ t + φ x := by
        simpa only [abs_of_nonneg (hφ₀ t), abs_of_nonneg (hφ₀ x)] using abs_sub (φ t) (φ x)
      calc
        _ ≤ (φ t + φ x) * K t := mul_le_mul_of_nonneg_right hφS (hK t)
        _ = ((1 + t ^ 2) * K t) * V t := by rw [← hV_eq]; ring
        _ ≤ (C * z.im) * V t := mul_le_mul_of_nonneg_right h (hV₀ t)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (hK t))
  have hMsmall : M * z.im ≤ ε / 3 := by
    have hp : z.im ≤ ε / (3 * (M + 1)) := hzIm.le.trans hηM
    have h := (le_div_iff₀ (by positivity : 0 < 3 * (M + 1))).mp hp
    nlinarith
  rw [Real.dist_eq, cartwrightLogPoisson_eq_integral hf hzPos]
  have hEq : (∫ t, φ t * K t) - φ x = ∫ t, (φ t - φ x) * K t := by
    calc
      _ = (∫ t, φ t * K t) - ∫ t, φ x * K t := by rw [integral_const_mul, hMass, mul_one]
      _ = _ := by
        rw [← integral_sub hIntφ hIntX]
        exact integral_congr_ae (Eventually.of_forall fun t => (sub_mul (φ t) (φ x) (K t)).symm)
  change |(∫ t, φ t * K t) - φ x| < ε
  rw [hEq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, ‖(φ t - φ x) * K t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (ε / 3) * K t + (C * z.im) * V t :=
      integral_mono hIntDiff.norm ((hIntK.const_mul _).add (hV.const_mul _)) hBnd
    _ = ε / 3 + M * z.im := by
      rw [integral_add (hIntK.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul,
        hMass, mul_one]
      dsimp [M]
      ring
    _ < ε := by linarith

end SineBetaMom

end
