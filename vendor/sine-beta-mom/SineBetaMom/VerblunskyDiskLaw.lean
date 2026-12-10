module

public import SineBetaMom.Verblunsky
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

theorem polarCoord_symm_eq_unitPoint (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r:ℂ)*unitPoint θ := by
  rw [Complex.polarCoord_symm_apply, unitPoint, mul_comm Complex.I, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private theorem beta_one_pdf {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo (0:ℝ) 1) :
    betaPDF 1 b x = ENNReal.ofReal (b*(1-x)^(b-1)) := by
  have hB : beta 1 b = b⁻¹ := by
    rw [beta, Real.Gamma_one, one_mul, add_comm 1 b, Real.Gamma_add_one hb.ne']
    field_simp [(Real.Gamma_pos_of_pos hb).ne', hb.ne']
  rw [betaPDF_of_pos_lt_one hx.1 hx.2, hB, one_div, inv_inv, sub_self,
    Real.rpow_zero, mul_one]

private theorem lintegral_beta_one_sqrt {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f (Real.sqrt x) ∂betaMeasure 1 b) =
      ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (2*b*r*(1-r^2)^(b-1)) * f r := by
  have hm : Measurable (betaPDF 1 b) := (measurable_betaPDFReal _ _).ennreal_ofReal
  have hfS : Measurable (fun x : ℝ => f (Real.sqrt x)) := hf.comp Real.continuous_sqrt.measurable
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hfS]
  simp only [Pi.mul_apply]
  have hInd : (fun x => betaPDF 1 b x * f (Real.sqrt x)) =
      (Ioo (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (b*(1-x)^(b-1)) * f (Real.sqrt x)) := by
    funext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [beta_one_pdf hb hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hx₀ : x ≤ 0
      · rw [betaPDF_eq_zero_of_nonpos hx₀, zero_mul]
      · have : 1 ≤ x := le_of_not_gt fun h => hx ⟨lt_of_not_ge hx₀,h⟩
        rw [betaPDF_eq_zero_of_one_le this, zero_mul]
  rw [hInd, lintegral_indicator measurableSet_Ioo]
  have hImg : (fun r : ℝ => r^2) '' Ioo 0 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨sq_pos_of_pos hr.1, by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)]⟩
    · intro hx
      exact ⟨Real.sqrt x, ⟨Real.sqrt_pos_of_pos hx.1, by
        simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx.1.le hx.2⟩,
        Real.sq_sqrt hx.1.le⟩
  conv_lhs => rw [← hImg]
  have hD (r : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    exact ((hasDerivAt_id r).pow 2).congr_deriv (by simp)
  have hMono : MonotoneOn (fun r : ℝ => r^2) (Ioo 0 1) := by
    intro x hx y hy hxy
    exact pow_le_pow_left₀ hx.1.le hxy _
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun r _ => (hD r).hasDerivWithinAt) hMono]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [Real.sqrt_sq hr.1.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le hr.1.le)]
  congr 2
  ring

/-- The radially sampled Verblunsky law has the standard beta density on the
unit disk, with respect to planar Lebesgue measure. -/
theorem lintegral_verblunskyLaw_disk (β : ℝ) (hβ : 0 < β) (j : ℕ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    let b := β*((j:ℝ)+1)/2
    (∫⁻ z, f z ∂verblunskyLaw β j) =
      ∫⁻ z in Metric.ball (0:ℂ) 1, ENNReal.ofReal (b/Real.pi*(1-‖z‖^2)^(b-1))*f z := by
  let b := β*((j:ℝ)+1)/2
  have hb : 0 < b := by dsimp [b]; positivity
  let : IsProbabilityMeasure (betaMeasure 1 b) := isProbabilityMeasureBeta zero_lt_one hb
  let G (x : ℝ × ℝ) := (Real.sqrt x.1 : ℂ)*unitPoint x.2
  have hG : Measurable G := by unfold G unitPoint; fun_prop
  let D := Metric.ball (0:ℂ) 1
  let W (z : ℂ) := ENNReal.ofReal (b/Real.pi*(1-‖z‖^2)^(b-1))*f z
  let Wd := D.indicator W
  have hmW : Measurable W := by unfold W; fun_prop
  have hmWd : Measurable Wd := hmW.indicator Metric.isOpen_ball.measurableSet
  have hmθ (θ : ℝ) : Measurable fun r : ℝ => f ((r:ℂ)*unitPoint θ) := by fun_prop
  have hmG : Measurable (fun p => f (G p)) := hf.comp hG
  have hinv : (ENNReal.ofReal (2*Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by positivity)
  change (∫⁻ z, f z ∂((betaMeasure 1 b).prod uniformAngle).map G) = ∫⁻ z in D, W z
  rw [lintegral_map hf hG, lintegral_prod_symm' _ hmG,
    uniformAngle, lintegral_smul_measure]
  simp only [smul_eq_mul]
  simp_rw [show ∀ θ x : ℝ, G (x,θ) = ((Real.sqrt x:ℝ):ℂ)*unitPoint θ from fun _ _ => rfl,
    lintegral_beta_one_sqrt hb (hmθ _)]
  rw [angleVolume, angleInterval, ← setLIntegral_congr (μ := volume) Ioo_ae_eq_Ico,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod_symm]
  · simp only [smul_eq_mul]
    have hF (θ : ℝ) :
        (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * Wd (Complex.polarCoord.symm (r,θ))) =
          (ENNReal.ofReal (2*Real.pi))⁻¹ *
            ∫⁻ r in Ioo (0:ℝ) 1,
              ENNReal.ofReal (2*b*r*(1-r^2)^(b-1))*f ((r:ℂ)*unitPoint θ) := by
      have hR : (fun r => ENNReal.ofReal r * Wd (Complex.polarCoord.symm (r,θ))) =
          (Iio (1:ℝ)).indicator
            (fun r => ENNReal.ofReal r *
              (ENNReal.ofReal (b/Real.pi*(1-|r|^2)^(b-1))*f ((r:ℂ)*unitPoint θ))) := by
        funext r
        rw [polarCoord_symm_eq_unitPoint]
        by_cases hr : |r| < 1
        · rw [indicator_of_mem (show r ∈ Iio (1:ℝ) from (le_abs_self r).trans_lt hr)]
          unfold Wd
          have hBall : (r:ℂ)*unitPoint θ ∈ D := by
            simpa [D, Metric.mem_ball, dist_zero_right, norm_mul, norm_unitPoint] using hr
          rw [indicator_of_mem hBall]
          simp [W, norm_unitPoint]
        · by_cases hr0 : r ≤ 0
          · by_cases h : r < 1 <;> simp [h, ENNReal.ofReal_eq_zero.mpr hr0]
          · have hr' : 1 ≤ r := by
              rw [abs_of_pos (lt_of_not_ge hr0)] at hr
              exact le_of_not_gt hr
            have hBall : (r:ℂ)*unitPoint θ ∉ D := by
              simpa [D, Metric.mem_ball, dist_zero_right, norm_mul, norm_unitPoint] using hr
            unfold Wd
            rw [indicator_of_notMem hBall, mul_zero, indicator_of_notMem (show r ∉ Iio (1:ℝ) from not_lt.mpr hr')]
      rw [hR, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, ← lintegral_const_mul' _ _ hinv]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [abs_of_pos hr.1]
      have hπ : 0 < 2*Real.pi := by positivity
      rw [← ENNReal.ofReal_inv_of_pos hπ]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.1.le]
      conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le)]
      congr 2
      field_simp [Real.pi_ne_zero]
    change _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * Wd (Complex.polarCoord.symm (r,θ))
    simp_rw [hF]
    rw [lintegral_const_mul' _ _ hinv]
  · have hm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp_rw [show ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = (p.1:ℂ)*unitPoint p.2 from
        fun p => polarCoord_symm_eq_unitPoint p.1 p.2]
      exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
        (continuous_unitPoint.measurable.comp measurable_snd)
    exact ((measurable_fst.ennreal_ofReal).mul (hmWd.comp hm)).aemeasurable

end SineBetaMom

end
