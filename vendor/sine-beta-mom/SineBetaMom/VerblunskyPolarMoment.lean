module

public import SineBetaMom.VerblunskyDiskLaw
public import SineBetaMom.VerblunskyTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem lintegral_betaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (u^(a-1)*(1-u)^(b-1))) =
      ENNReal.ofReal (beta a b) := by
  have hB := beta_pos ha hb
  have hI := (lintegral_betaPDF (α := a) (β := b)).symm.trans (lintegral_betaPDF_eq_one ha hb)
  calc
    _ = ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (beta a b) *
        ENNReal.ofReal (1/beta a b*u^(a-1)*(1-u)^(b-1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← ENNReal.ofReal_mul hB.le]
      congr 1
      field_simp [hB.ne']
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI, mul_one]

private theorem lintegral_scaled_betaKernel {b s d : ℝ} (hb : 0 < b) (hs : 0 ≤ s)
    (hd : 0 < d) :
    (∫⁻ r in Ioo (0:ℝ) d, ENNReal.ofReal (r^(b+s)*(d-r)^(b-1))) =
      ENNReal.ofReal (d^(2*b+s)*beta (b+s+1) b) := by
  let S (r : ℝ) := d*r
  have hImg : S '' Ioo (0:ℝ) 1 = Ioo 0 d := by
    ext r
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨mul_pos hd hu.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 hd⟩
    · intro hr
      exact ⟨r/d, ⟨div_pos hr.1 hd, (div_lt_one hd).mpr hr.2⟩, mul_div_cancel₀ _ hd.ne'⟩
  have hD (x : ℝ) : HasDerivWithinAt S d (Ioo (0:ℝ) 1) x :=
    (((hasDerivAt_id x).const_mul d).congr_deriv (mul_one _)).hasDerivWithinAt
  have hMono : MonotoneOn S (Ioo 0 1) := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hd.le
  rw [← hImg, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun x _ => hD x) hMono]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ← lintegral_betaKernel (by positivity : 0 < b+s+1) hb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  dsimp [S]
  rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  congr 1
  have hPow : d^(2*b+s) = d*d^(b+s)*d^(b-1) := by
    conv_lhs => rw [show 2*b+s = (1+(b+s))+(b-1) by ring]
    rw [Real.rpow_add hd (1+(b+s)) (b-1), Real.rpow_add hd 1 (b+s), Real.rpow_one]
  rw [show d-d*u = d*(1-u) by ring, Real.mul_rpow hd.le hu.1.le,
    Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le), show b+s+1-1 = b+s by ring,
    hPow]
  ring

private theorem sub_norm_sq_unitPoint (r θ : ℝ) :
    ‖(1:ℂ)-(r:ℂ)*unitPoint θ‖^2 = 1+r^2-2*r*Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (unitPoint θ), norm_unitPoint]
  rw [show ((1:ℂ) * (starRingEnd ℂ) ((r:ℂ)*unitPoint θ)).re = r*Real.cos θ by
    simp only [one_mul, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, unitPoint, Complex.exp_re, Complex.mul_re,
      Complex.I_re, Complex.mul_im, Complex.I_im]
    simp]
  ring

private theorem unitPoint_polar_log {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (Complex.log ((r:ℂ)*unitPoint θ)).re = Real.log r ∧
      (Complex.log ((r:ℂ)*unitPoint θ)).im = θ := by
  constructor
  · rw [Complex.log_re, norm_mul, norm_unitPoint, mul_one, Complex.norm_of_nonneg hr.le]
  · rw [Complex.log_im, Complex.arg_real_mul _ hr, unitPoint, mul_comm Complex.I, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).mpr]
    exact ⟨hθ.1, by linarith [hθ.2]⟩

private theorem cos_pos_iff_narrow {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    0 < Real.cos θ ↔ θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  refine ⟨fun h => ⟨?_, ?_⟩, Real.cos_pos_of_mem_Ioo⟩
  · by_contra! h'
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi/2 ≤ -θ)
      (by linarith [hθ.1, Real.pi_pos] : -θ ≤ Real.pi+Real.pi/2)
    exact (not_le.mpr h) (by simpa only [Real.cos_neg] using hc)
  · by_contra! h'
    exact (not_le.mpr h) (Real.cos_nonpos_of_pi_div_two_le_of_le h'
      (by linarith [hθ.2, Real.pi_pos]))

/-- Direct polar-coordinate reduction of the mixed Verblunsky transform to a
one-dimensional cosine integral. The radial endpoint beta integral is evaluated. -/
theorem integral_verblunsky_mixed_eq_cosine (β : ℝ) (hβ : 0 < β) (j : ℕ) (s t : ℝ) (hs : 0 ≤ s) :
    let b := β*((j:ℝ)+1)/2
    (∫ z, Real.exp (s*(Complex.log (1-z)).re+t*(Complex.log (1-z)).im)
      ∂verblunskyLaw β j) =
        (b/Real.pi * beta (b+s+1) b * (2:ℝ)^(2*b+s)) *
          ∫ θ in Ioo (-(Real.pi/2)) (Real.pi/2), Real.cos θ^(2*b+s)*Real.exp (t*θ) := by
  let b := β*((j:ℝ)+1)/2
  have hb : 0 < b := by dsimp [b]; positivity
  let D := Metric.ball (0:ℂ) 1
  let f (z : ℂ) := Real.exp (s*(Complex.log (1-z)).re+t*(Complex.log (1-z)).im)
  have hf : Measurable f := by
    unfold f
    fun_prop
  let W (z : ℂ) := ENNReal.ofReal (b/Real.pi*(1-‖z‖^2)^(b-1))*ENNReal.ofReal (f z)
  let F (w : ℂ) := (D.indicator W) (1-w)
  have hW : Measurable W := by unfold W; fun_prop
  have hDW : Measurable (D.indicator W) := hW.indicator Metric.isOpen_ball.measurableSet
  have hF : Measurable F := hDW.comp (by fun_prop)
  have hM := lintegral_verblunskyLaw_disk β hβ j hf.ennreal_ofReal
  have hRot : MeasurePreserving (fun w : ℂ => 1-w) volume volume := volume.measurePreserving_sub_left 1
  have hMap := lintegral_map (μ := (volume : Measure ℂ)) hDW hRot.measurable
  rw [hRot.map_eq] at hMap
  have hI : (∫⁻ z, ENNReal.ofReal (f z) ∂verblunskyLaw β j) = ∫⁻ w, F w := by
    rw [hM, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact hMap
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod_symm] at hI
  · simp only [smul_eq_mul] at hI
    let A := Ioo (-(Real.pi/2)) (Real.pi/2)
    let C := b/Real.pi * beta (b+s+1) b * (2:ℝ)^(2*b+s)
    let g (θ : ℝ) := Real.cos θ^(2*b+s)*Real.exp (t*θ)
    have hC : 0 ≤ C := by dsimp [C]; apply mul_nonneg <;> positivity [beta_pos (by positivity : 0 < b+s+1) hb]
    have hR (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
        (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * F (Complex.polarCoord.symm (r,θ))) =
          A.indicator (fun θ => ENNReal.ofReal C*ENNReal.ofReal (g θ)) θ := by
      let d := 2*Real.cos θ
      have hBall {r : ℝ} (hr : 0 < r) : 1-Complex.polarCoord.symm (r,θ) ∈ D ↔ r < d := by
        rw [polarCoord_symm_eq_unitPoint]
        simp only [D, Metric.mem_ball, dist_zero_right]
        rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, sub_norm_sq_unitPoint]
        simp only [one_pow]
        rw [← sub_pos, show 1-(1+r^2-2*r*Real.cos θ) = r*(d-r) by dsimp [d]; ring,
          mul_pos_iff_of_pos_left hr, sub_pos]
      by_cases htθ : θ ∈ A
      · have hc := Real.cos_pos_of_mem_Ioo htθ
        have hd : 0 < d := mul_pos two_pos hc
        rw [indicator_of_mem htθ]
        have hRad :
            (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * F (Complex.polarCoord.symm (r,θ))) =
              ENNReal.ofReal (b/Real.pi*Real.exp (t*θ)) *
                ∫⁻ r in Ioo (0:ℝ) d, ENNReal.ofReal (r^(b+s)*(d-r)^(b-1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← Iio_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iio,
            ← lintegral_indicator measurableSet_Iio]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          by_cases hrd : r < d
          · rw [indicator_of_mem (show r ∈ Iio d from hrd)]
            unfold F
            rw [indicator_of_mem ((hBall hr).mpr hrd), polarCoord_symm_eq_unitPoint]
            have h1 : 0 ≤ b/Real.pi := by positivity
            have h2 : 0 ≤ r*(d-r) := mul_nonneg hr.le (sub_nonneg.mpr hrd.le)
            have hLog := unitPoint_polar_log hr hθ
            dsimp [f,W]
            rw [sub_sub_cancel, hLog.1, hLog.2, sub_norm_sq_unitPoint,
              show 1-(1+r^2-2*r*Real.cos θ) = r*(d-r) by dsimp [d]; ring,
              Real.mul_rpow hr.le (sub_nonneg.mpr hrd.le), Real.exp_add,
              mul_comm s, ← Real.rpow_def_of_pos hr]
            have h3 : 0 ≤ b/Real.pi*(r^(b-1)*(d-r)^(b-1)) :=
              mul_nonneg h1 (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (sub_nonneg.mpr hrd.le) _))
            rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hr.le,
              ← ENNReal.ofReal_mul (mul_nonneg h1 (Real.exp_pos _).le)]
            congr 1
            rw [show b+s = 1+(b-1)+s by ring, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
            ring
          · unfold F
            rw [indicator_of_notMem (mt (hBall hr).mp hrd), indicator_of_notMem hrd, mul_zero]
        rw [hRad, lintegral_scaled_betaKernel hb hs hd,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ b/Real.pi*Real.exp (t*θ)),
          ← ENNReal.ofReal_mul hC]
        congr 1
        dsimp [C, g, d]
        rw [Real.mul_rpow two_pos.le hc.le]
        ring
      · have hc : Real.cos θ ≤ 0 := le_of_not_gt fun h => htθ ((cos_pos_iff_narrow hθ).mp h)
        rw [indicator_of_notMem htθ]
        refine setLIntegral_eq_zero measurableSet_Ioi fun r hr => ?_
        have hrd : ¬ r < d := not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos two_pos.le hc).trans hr.le)
        unfold F
        rw [indicator_of_notMem (mt (hBall hr).mp hrd), mul_zero]
        rfl
    have hNarrow : A ⊆ Ioo (-Real.pi) Real.pi := by
      intro θ hθ
      exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hInt :
        (∫⁻ z, ENNReal.ofReal (f z) ∂verblunskyLaw β j) =
          ENNReal.ofReal C * ∫⁻ θ in A, ENNReal.ofReal (g θ) := by
      rw [hI]
      trans ∫⁻ θ in Ioo (-Real.pi) Real.pi, A.indicator (fun θ => ENNReal.ofReal C *
        ENNReal.ofReal (g θ)) θ
      · exact setLIntegral_congr_fun measurableSet_Ioo hR
      · rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr hNarrow, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hf.aestronglyMeasurable, hInt, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
    congr 1
    symm
    exact integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun θ hθ => mul_nonneg (Real.rpow_nonneg (Real.cos_pos_of_mem_Ioo hθ).le _) (Real.exp_pos _).le)
      (by fun_prop)
  · have hP : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp_rw [show ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = (p.1:ℂ)*unitPoint p.2 from
        fun p => polarCoord_symm_eq_unitPoint p.1 p.2]
      exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
        (continuous_unitPoint.measurable.comp measurable_snd)
    exact (measurable_fst.ennreal_ofReal.mul (hF.comp hP)).aemeasurable

end SineBetaMom

end
