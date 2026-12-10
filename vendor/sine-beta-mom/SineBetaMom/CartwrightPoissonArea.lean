module

public import SineBetaMom.CartwrightKrein
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- A fixed rectangle containing the upper half of the unit disk. -/
def cartwrightUpperRectangle : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2

theorem measurableSet_cartwrightUpperRectangle : MeasurableSet cartwrightUpperRectangle :=
  measurableSet_Icc.prod measurableSet_Ioo

private theorem lintegral_cauchyKernel (a : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫⁻ x : ℝ, ENNReal.ofReal (y / ((x - a) ^ 2 + y ^ 2))) = ENNReal.ofReal Real.pi := by
  let z : ℂ := (a : ℂ) + (y : ℂ) * I
  have hzim : z.im = y := by simp [z, Complex.mul_im]
  have hzre : z.re = a := by simp [z, Complex.mul_re]
  have hz : 0 < z.im := hzim.symm ▸ hy
  have hE (x : ℝ) : y / ((x - a) ^ 2 + y ^ 2) = Real.pi * upperPoissonKernel z x := by
    have hNorm : ‖(x : ℂ) - z‖ ^ 2 = (x - a) ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hzim, hzre]
      ring
    rw [upperPoissonKernel, hzim, hNorm]
    field_simp [Real.pi_ne_zero]
  simp_rw [hE]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_upperPoissonKernel hz).const_mul Real.pi)
    (Eventually.of_forall fun x => mul_nonneg Real.pi_pos.le (upperPoissonKernel_nonneg hz x)),
    integral_const_mul, integral_upperPoissonKernel_eq_one hz, mul_one]

private noncomputable def scaledCartwrightPoissonKernel (R t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (R⁻¹ ^ 2 + (t / R) ^ 2) * (p.2 / ((p.1 - t / R) ^ 2 + p.2 ^ 2))

private theorem scaledCartwrightPoissonKernel_eq {R : ℝ} (hR : 0 < R) (t : ℝ) (p : ℝ × ℝ) :
    scaledCartwrightPoissonKernel R t p =
      cartwrightWeightedPoissonKernel ((R : ℂ) * Complex.measurableEquivRealProd.symm p) t / R := by
  have hp : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd, Complex.mul_re, Complex.mul_im]
  have him : (((R : ℂ) * Complex.measurableEquivRealProd.symm p)).im = R * p.2 := by
    rw [hp]
    simp [Complex.mul_im, Complex.add_im, mul_comm]
  have hre : (((R : ℂ) * Complex.measurableEquivRealProd.symm p)).re = R * p.1 := by
    rw [hp]
    simp [Complex.mul_re, Complex.add_re, mul_comm]
  have hN : ‖(R : ℂ) * Complex.measurableEquivRealProd.symm p - (t : ℂ)‖ ^ 2 =
      R ^ 2 * ((p.1 - t / R) ^ 2 + p.2 ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hre, him]
    field_simp
    ring
  rw [cartwrightWeightedPoissonKernel, him, hN, scaledCartwrightPoissonKernel]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  field_simp

private theorem measurable_scaledCartwrightPoissonKernel (R : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => scaledCartwrightPoissonKernel R q.1 q.2) := by
  unfold scaledCartwrightPoissonKernel
  fun_prop

private noncomputable def cartwrightPoissonArea (R t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in cartwrightUpperRectangle, ENNReal.ofReal (scaledCartwrightPoissonKernel R t p)

private theorem measurable_cartwrightPoissonArea (R : ℝ) :
    Measurable (cartwrightPoissonArea R) :=
  Measurable.lintegral_prod_right (measurable_scaledCartwrightPoissonKernel R).ennreal_ofReal

private theorem cartwrightPoissonArea_le (R t : ℝ) :
    cartwrightPoissonArea R t ≤ ENNReal.ofReal (2 * Real.pi * (R⁻¹ ^ 2 + (t / R) ^ 2)) := by
  let A := R⁻¹ ^ 2 + (t / R) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold cartwrightPoissonArea cartwrightUpperRectangle
  change (∫⁻ p in Icc (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2,
      ENNReal.ofReal (scaledCartwrightPoissonKernel R t p) ∂(volume.prod volume)) ≤ _
  have hM : Measurable (fun p => ENNReal.ofReal (scaledCartwrightPoissonKernel R t p)) :=
    ((measurable_scaledCartwrightPoissonKernel R).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← Measure.prod_restrict, lintegral_prod_symm _ hM.aemeasurable]
  calc
    _ ≤ ∫⁻ y in Ioo (0 : ℝ) 2, ENNReal.ofReal (A * Real.pi) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
      have hyP : 0 < y := hy.1
      calc
        _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (scaledCartwrightPoissonKernel R t (x, y)) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := by
          change (∫⁻ x : ℝ, ENNReal.ofReal (A * (y / ((x - t / R) ^ 2 + y ^ 2)))) = _
          simp only [ENNReal.ofReal_mul hA]
          rw [lintegral_const_mul _ (by fun_prop), lintegral_cauchyKernel (t / R) hyP,
            ← ENNReal.ofReal_mul hA]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (mul_nonneg hA Real.pi_pos.le)]
      exact congrArg ENNReal.ofReal (by dsimp [A]; ring)

private theorem cartwrightPoissonArea_le_far {R t : ℝ} (hR : 1 ≤ R) (hFar : 4 ≤ |t / R|) :
    cartwrightPoissonArea R t ≤ 80 := by
  let a := t / R
  let A := R⁻¹ ^ 2 + a ^ 2
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hInv : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR₀.le) (inv_le_one_of_one_le₀ hR)
  have ha : 16 ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hFar 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hAbs (p : ℝ × ℝ) (hp : p ∈ cartwrightUpperRectangle) : |a| / 2 ≤ |p.1 - a| := by
    have hx : |p.1| ≤ 2 := abs_le.mpr hp.1
    have h := abs_sub_abs_le_abs_sub a p.1
    rw [abs_sub_comm a p.1] at h
    linarith
  have hPoint (p : ℝ × ℝ) (hp : p ∈ cartwrightUpperRectangle) :
      scaledCartwrightPoissonKernel R t p ≤ 10 := by
    have hY : 0 < p.2 := hp.2.1
    have hY₂ : p.2 ≤ 2 := hp.2.2.le
    have hDen : a ^ 2 / 4 ≤ (p.1 - a) ^ 2 + p.2 ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ |a| / 2) (hAbs p hp) 2
      rw [div_pow, sq_abs, sq_abs] at h
      nlinarith [sq_nonneg p.2]
    change A * (p.2 / ((p.1 - a) ^ 2 + p.2 ^ 2)) ≤ 10
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (p.1 - a) ^ 2 + p.2 ^ 2)).mpr
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hT := mul_le_mul_of_nonneg_left hY₂ hA
    dsimp [A] at hT
    linarith
  unfold cartwrightPoissonArea
  calc
    _ ≤ ∫⁻ _p in cartwrightUpperRectangle, (10 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_cartwrightUpperRectangle] with p hp
      exact (ENNReal.ofReal_le_ofReal (hPoint p hp)).trans_eq (by norm_num)
    _ = _ := by
      change (∫⁻ _p in Icc (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2, (10 : ℝ≥0∞) ∂(volume.prod volume)) = _
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
      norm_num

private theorem cartwrightPoissonArea_uniform {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    cartwrightPoissonArea R t ≤ ENNReal.ofReal (34 * Real.pi + 80) := by
  by_cases hFar : 4 ≤ |t / R|
  · exact (cartwrightPoissonArea_le_far hR hFar).trans
      (by simpa using ENNReal.ofReal_le_ofReal (show 80 ≤ 34 * Real.pi + 80 by linarith [Real.pi_pos]))
  have hInv : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR)
  have ha : (t / R) ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ (abs_nonneg (t / R)) (le_of_not_ge hFar) 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  refine (cartwrightPoissonArea_le R t).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_le_mul_of_nonneg_left (show R⁻¹ ^ 2 + (t / R) ^ 2 ≤ 17 by linarith) Real.pi_pos.le]

private theorem tendsto_cartwrightPoissonArea (t : ℝ) :
    Tendsto (fun R => cartwrightPoissonArea R t) atTop (𝓝 0) := by
  have hI := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hD : Tendsto (fun R : ℝ => t / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hI.const_mul t
  have hR := ((hI.pow 2).add (hD.pow 2)).const_mul (2 * Real.pi)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] at hR
  have hT := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
  rw [ENNReal.ofReal_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => zero_le) (fun R => cartwrightPoissonArea_le R t)

private theorem tendsto_integral_cartwrightPoissonArea (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun R => ∫⁻ t, cartwrightPoissonArea R t ∂μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := cartwrightPoissonArea) (f := fun _ => 0) (fun _ => ENNReal.ofReal (34 * Real.pi + 80))
    (Eventually.of_forall measurable_cartwrightPoissonArea)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hR => Eventually.of_forall (cartwrightPoissonArea_uniform hR))
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (Eventually.of_forall tendsto_cartwrightPoissonArea)
  simpa only [lintegral_zero] using h

/-- The scaled logarithmic L¹ error on a fixed upper rectangle. -/
noncomputable def cartwrightUpperAreaError (v : ℂ → ℝ) (a R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in cartwrightUpperRectangle, ENNReal.ofReal
    |v ((R : ℂ) * Complex.measurableEquivRealProd.symm p) / R - a * p.2|

private theorem tendsto_cartwrightUpperAreaError_of_positive_harmonic {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hN : ∀ z : ℂ, 0 < z.im → 0 ≤ v z) (hI : 0 < v I) :
    ∃ a : ℝ, Tendsto (cartwrightUpperAreaError v a) atTop (𝓝 0) := by
  obtain ⟨a, μ, -, hμ, hRep⟩ := harmonicUpperHalfPlane_eq_weightedPoisson hv hN hI
  let _ : IsFiniteMeasure μ := hμ
  refine ⟨a, ?_⟩
  have hT := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (v I))
    (tendsto_integral_cartwrightPoissonArea μ) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  let K : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (scaledCartwrightPoissonKernel R q.2 q.1)
  let ρ := volume.restrict cartwrightUpperRectangle
  have hK : Measurable K := (measurable_scaledCartwrightPoissonKernel R).ennreal_ofReal.comp measurable_swap
  have hF : (∫⁻ t, cartwrightPoissonArea R t ∂μ) = ∫⁻ p, ∫⁻ t, K (p, t) ∂μ ∂ρ := by
    exact ((lintegral_prod _ (hK.comp measurable_swap).aemeasurable).symm.trans
      (lintegral_prod_swap K)).trans (lintegral_prod _ hK.aemeasurable)
  rw [hF, ← lintegral_const_mul _ (Measurable.lintegral_prod_right hK), cartwrightUpperAreaError]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_cartwrightUpperRectangle] with p hp
  let z : ℂ := (R : ℂ) * Complex.measurableEquivRealProd.symm p
  have hZ : z.im = R * p.2 := by
    simp [z, Complex.measurableEquivRealProd, Complex.mul_im]
  have hP : 0 < p.2 := hp.2.1
  have hz : 0 < z.im := hZ.symm ▸ mul_pos hR hP
  obtain ⟨hInt, hEq⟩ := hRep z hz
  have hER : v z / R - a * p.2 = v I * ∫ t, cartwrightWeightedPoissonKernel z t / R ∂μ := by
    rw [hEq, hZ, integral_div]
    field_simp
    ring
  have hQ (t : ℝ) : 0 ≤ cartwrightWeightedPoissonKernel z t / R :=
    div_nonneg (cartwrightWeightedPoissonKernel_nonneg hz.le t) hR.le
  have hPos : 0 ≤ v I * (∫ t, cartwrightWeightedPoissonKernel z t / R ∂μ) :=
    mul_nonneg hI.le (integral_nonneg hQ)
  change ENNReal.ofReal (v I) * (∫⁻ t, K (p, t) ∂μ) = ENNReal.ofReal |v z / R - a * p.2|
  rw [hER, abs_of_nonneg hPos, ENNReal.ofReal_mul hI.le,
    ofReal_integral_eq_lintegral_ofReal (hInt.div_const R) (Eventually.of_forall hQ)]
  congr 1
  apply lintegral_congr
  intro t
  exact congrArg ENNReal.ofReal (scaledCartwrightPoissonKernel_eq hR t p)

/-- Area (L^1) convergence on a fixed upper rectangle to a linear
function of the imaginary coordinate. The real line may contain zeros,
and no bound on the reciprocal distance to that line is imposed. -/
theorem tendsto_cartwrightUpperAreaError_of_logNorm {f : ℂ → ℂ} (hf : IsCartwright f)
    (hF : ∀ z : ℂ, 0 < z.im → f z ≠ 0) :
    ∃ a : ℝ, Tendsto (cartwrightUpperAreaError (fun z => Real.log ‖f z‖) a) atTop (𝓝 0) := by
  obtain ⟨m, hM, hPos, hMaj⟩ := cartwright_has_upper_harmonic_majorant hf
  let v : ℂ → ℝ := fun z => m z + 1
  let w : ℂ → ℝ := fun z => v z - Real.log ‖f z‖
  have hL : HarmonicOnNhd (fun z => Real.log ‖f z‖) {z : ℂ | 0 < z.im} :=
    fun z hz => (hf.1.analyticAt z).harmonicAt_log_norm (hF z hz)
  have hv : HarmonicOnNhd v {z : ℂ | 0 < z.im} := fun z hz => (hM z hz).add (harmonicAt_const 1)
  have hw : HarmonicOnNhd w {z : ℂ | 0 < z.im} := hv.sub hL
  have hvN (z : ℂ) (hz : 0 < z.im) : 0 < v z := by
    have h := hPos z hz
    dsimp [v]
    linarith
  have hwN (z : ℂ) (hz : 0 < z.im) : 0 < w z := by
    have h := hMaj z hz
    dsimp [w, v]
    linarith
  obtain ⟨a, ha⟩ := tendsto_cartwrightUpperAreaError_of_positive_harmonic hv (fun z hz => (hvN z hz).le) (hvN I (by simp))
  obtain ⟨b, hb⟩ := tendsto_cartwrightUpperAreaError_of_positive_harmonic hw (fun z hz => (hwN z hz).le) (hwN I (by simp))
  refine ⟨a - b, ?_⟩
  have hLim := ha.add hb
  rw [add_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold cartwrightUpperAreaError
  let g : ℝ × ℝ → ℂ := fun p => (R : ℂ) * Complex.measurableEquivRealProd.symm p
  have hg : Continuous g := continuous_const.mul (Complex.equivRealProdCLM.symm.continuous)
  have hgU : MapsTo g cartwrightUpperRectangle {z : ℂ | 0 < z.im} := by
    intro p hp
    have hP : 0 < p.2 := hp.2.1
    change 0 < (g p).im
    simpa [g, Complex.measurableEquivRealProd, Complex.mul_im] using mul_pos hR hP
  have hCV : ContinuousOn (fun p => |v (g p) / R - a * p.2|) cartwrightUpperRectangle :=
    (((hv.continuousOn.comp hg.continuousOn hgU).div_const _).sub
      (continuous_const.mul continuous_snd).continuousOn).abs
  classical
  have hMV := hCV.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    measurableSet_cartwrightUpperRectangle
  have hAE : AEMeasurable (fun p => |v (g p) / R - a * p.2|) (volume.restrict cartwrightUpperRectangle) :=
    hMV.aemeasurable.congr (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_cartwrightUpperRectangle] with p hp
      exact piecewise_eq_of_mem _ _ _ hp)
  rw [← lintegral_add_left' hAE.ennreal_ofReal]
  apply lintegral_mono
  intro p
  let z := (R : ℂ) * Complex.measurableEquivRealProd.symm p
  have hE : Real.log ‖f z‖ / R - (a - b) * p.2 =
      (v z / R - a * p.2) - (w z / R - b * p.2) := by
    dsimp [w]
    rw [sub_div, sub_mul]
    ring
  change ENNReal.ofReal |Real.log ‖f z‖ / R - (a - b) * p.2| ≤
    ENNReal.ofReal |v z / R - a * p.2| + ENNReal.ofReal |w z / R - b * p.2|
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hE]
  exact abs_sub _ _

end SineBetaMom

end
