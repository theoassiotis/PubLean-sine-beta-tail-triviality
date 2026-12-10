module

public import SineBetaMom.CartwrightHalfPlane
public import SineBetaMom.CartwrightQuadrant
public import SineBetaMom.CartwrightUpperPoisson
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

open Complex Filter InnerProductSpace Set
open scoped ComplexConjugate Topology

namespace SineBetaMom

private noncomputable def closedCartwrightLogPoisson (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  if 0 < z.im then cartwrightLogPoisson f z else Real.posLog ‖f (z.re : ℂ)‖

private theorem continuousOn_closedCartwrightLogPoisson {f : ℂ → ℂ} (hf : IsCartwright f) :
    ContinuousOn (closedCartwrightLogPoisson f) {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  by_cases hzP : 0 < z.im
  · have hC := (harmonicOnNhd_cartwrightLogPoisson hf z hzP).1.continuousAt
    have hE : cartwrightLogPoisson f =ᶠ[𝓝 z] closedCartwrightLogPoisson f :=
      Filter.mem_of_superset ((Complex.isOpen_im_gt 0).mem_nhds hzP)
        fun w (hw : 0 < w.im) => (ite_eq_left hw).symm
    exact (hC.congr hE).continuousWithinAt
  have hzI : z.im = 0 := le_antisymm (le_of_not_gt hzP) hz
  have hzR : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzI)
  have hS : {z : ℂ | 0 ≤ z.im} = {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0} := by
    ext w
    change 0 ≤ w.im ↔ 0 < w.im ∨ w.im = 0
    exact ⟨lt_or_eq_of_le', fun h => h.elim le_of_lt fun h => h.ge⟩
  rw [ContinuousWithinAt, hS, nhdsWithin_union]
  apply Tendsto.sup
  · have hT : Tendsto (cartwrightLogPoisson f) (𝓝[{w : ℂ | 0 < w.im}] z)
        (𝓝 (Real.posLog ‖f (z.re : ℂ)‖)) :=
      hzR.symm ▸ tendsto_cartwrightLogPoisson_ofReal hf z.re
    rw [closedCartwrightLogPoisson, ite_eq_right hzP]
    exact hT.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
      fun w (hw : 0 < w.im) => (ite_eq_left hw).symm)
  · have hC : Continuous (fun z : ℂ => Real.posLog ‖f (z.re : ℂ)‖) :=
      Real.continuous_posLog.comp ((hf.1.continuous.comp (Complex.continuous_ofReal.comp Complex.continuous_re)).norm)
    rw [closedCartwrightLogPoisson, ite_eq_right hzP]
    exact ((hC.tendsto z).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin
        fun w (hw : w.im = 0) => (ite_eq_right (by rw [hw]; exact lt_irrefl _)).symm)

private theorem closedCartwrightLogPoisson_nonneg {f : ℂ → ℂ} (hf : IsCartwright f) (z : ℂ) :
    0 ≤ closedCartwrightLogPoisson f z := by
  by_cases h : 0 < z.im
  · simpa only [closedCartwrightLogPoisson, ite_eq_left h] using cartwrightLogPoisson_nonneg hf h
  · simpa only [closedCartwrightLogPoisson, ite_eq_right h] using (Real.posLog_nonneg : 0 ≤ Real.posLog ‖f (z.re : ℂ)‖)

private noncomputable def kreinCorrected (f : ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(if 0 < z.im then
    cartwrightUpperSchwarz (fun t => Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) z
    else (Real.posLog ‖f (z.re : ℂ)‖ : ℂ))) * Complex.exp (I * (τ : ℂ) * z)

private theorem norm_kreinCorrected (f : ℂ → ℂ) (τ : ℝ) (z : ℂ) :
    ‖kreinCorrected f τ z‖ = ‖f z‖ * Real.exp (-closedCartwrightLogPoisson f z) *
      Real.exp (-τ * z.im) := by
  rw [kreinCorrected, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
  have hExp : (I * (τ : ℂ) * z).re = -τ * z.im := by simp [Complex.mul_re, Complex.mul_im]
  rw [hExp]
  by_cases hz : 0 < z.im <;> simp [closedCartwrightLogPoisson, cartwrightLogPoisson, hz]

private theorem differentiableAt_kreinCorrected {f : ℂ → ℂ} (hf : IsCartwright f)
    (τ : ℝ) {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (kreinCorrected f τ) z := by
  have hS := (analyticAt_cartwrightUpperSchwarz (integrable_cartwrightLogWeight hf) hz).differentiableAt
  have hA : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * (τ : ℂ) * w)) z := by fun_prop
  have hD := ((hf.1 z).mul hS.neg.cexp).mul hA
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [(Complex.isOpen_im_gt 0).mem_nhds hz] with w hw
  simp only [kreinCorrected, ite_eq_left hw, Pi.mul_apply, Pi.neg_apply]

private theorem continuousOn_norm_kreinCorrected {f : ℂ → ℂ} (hf : IsCartwright f) (τ : ℝ) :
    ContinuousOn (norm ∘ kreinCorrected f τ) {z : ℂ | 0 ≤ z.im} := by
  have hC := Real.continuous_exp.comp_continuousOn (continuousOn_closedCartwrightLogPoisson hf).neg
  have hE : Continuous (fun z : ℂ => Real.exp (-τ * z.im)) := by fun_prop
  exact ((hf.1.continuous.norm.continuousOn.mul hC).mul hE.continuousOn).congr
    fun z _ => norm_kreinCorrected f τ z

private theorem norm_kreinCorrected_on_real (f : ℂ → ℂ) (τ t : ℝ) :
    ‖kreinCorrected f τ (t : ℂ)‖ ≤ 1 := by
  rw [norm_kreinCorrected]
  simp only [Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one,
    closedCartwrightLogPoisson, lt_irrefl, ite_false, Complex.ofReal_re]
  by_cases h : ‖f (t : ℂ)‖ ≤ 1
  · have hLog := (Real.posLog_eq_zero_iff ‖f (t : ℂ)‖).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    simpa only [hLog, neg_zero, Real.exp_zero, mul_one] using h
  have hp : 0 < ‖f (t : ℂ)‖ := zero_lt_one.trans (lt_of_not_ge h)
  have hOne : 1 ≤ |‖f (t : ℂ)‖| := by rw [abs_of_nonneg (norm_nonneg _)]; exact (lt_of_not_ge h).le
  rw [Real.posLog_eq_log hOne, Real.exp_neg, Real.exp_log hp, mul_inv_cancel₀ hp.ne']

private theorem norm_kreinCorrected_growth {f : ℂ → ℂ} (hf : IsCartwright f)
    {A : ℝ} (hA : 1 < A) (hG : ∀ z, ‖f z‖ ≤ A ^ (1 + ‖z‖)) (z : ℂ) :
    ‖kreinCorrected f (Real.log A) z‖ ≤
      A * Real.exp (Real.log A * ‖z‖) * Real.exp (-(Real.log A) * z.im) := by
  have h0 : 0 < A := zero_lt_one.trans hA
  rw [norm_kreinCorrected]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ ‖f z‖ * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (closedCartwrightLogPoisson_nonneg hf z))) (norm_nonneg _)
    _ ≤ A ^ (1 + ‖z‖) := by simpa only [mul_one] using hG z
    _ = _ := by rw [Real.rpow_add h0, Real.rpow_one, Real.rpow_def_of_pos h0]

private theorem norm_kreinCorrected_exp_growth {f : ℂ → ℂ} (hf : IsCartwright f)
    {A : ℝ} (hA : 1 < A) (hG : ∀ z, ‖f z‖ ≤ A ^ (1 + ‖z‖)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖kreinCorrected f (Real.log A) z‖ ≤ A * Real.exp (Real.log A * ‖z‖) :=
  (norm_kreinCorrected_growth hf hA hG z).trans
    ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hA.le)) hz))
      (mul_nonneg (zero_lt_one.trans hA).le (Real.exp_pos _).le)).trans_eq (mul_one _))

private theorem norm_kreinCorrected_on_imag {f : ℂ → ℂ} (hf : IsCartwright f)
    {A : ℝ} (hA : 1 < A) (hG : ∀ z, ‖f z‖ ≤ A ^ (1 + ‖z‖)) {t : ℝ} (ht : 0 ≤ t) :
    ‖kreinCorrected f (Real.log A) ((t : ℂ) * I)‖ ≤ A := by
  have hIm : ((t : ℂ) * I).im = t := by simp [Complex.mul_im]
  have hN : ‖(t : ℂ) * I‖ = t := by
    simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  refine (norm_kreinCorrected_growth hf hA hG ((t : ℂ) * I)).trans_eq ?_
  rw [hIm, hN, neg_mul, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

private theorem norm_kreinCorrected_le {f : ℂ → ℂ} (hf : IsCartwright f)
    {A : ℝ} (hA : 1 < A) (hG : ∀ z, ‖f z‖ ≤ A ^ (1 + ‖z‖)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖kreinCorrected f (Real.log A) z‖ ≤ A := by
  let F := kreinCorrected f (Real.log A)
  have hA₀ : 0 ≤ A := (zero_lt_one.trans hA).le
  have hD (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ F z := differentiableAt_kreinCorrected hf _ hz
  have hC : ContinuousOn (norm ∘ F) {z : ℂ | 0 ≤ z.im} := continuousOn_norm_kreinCorrected hf _
  have hExp (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ ≤ A * Real.exp (Real.log A * ‖z‖) :=
    norm_kreinCorrected_exp_growth hf hA hG hz
  have hRe (t : ℝ) : ‖F (t : ℂ)‖ ≤ A := (norm_kreinCorrected_on_real f _ t).trans hA.le
  have hIm (t : ℝ) (ht : 0 ≤ t) : ‖F ((t : ℂ) * I)‖ ≤ A := norm_kreinCorrected_on_imag hf hA hG ht
  by_cases hzR : 0 ≤ z.re
  · have hD' : DifferentiableOn ℂ F upperRightQuadrant := fun w hw => (hD w hw.2).differentiableWithinAt
    exact norm_le_of_quadrant_boundary_and_exponential_growth hD' (hC.mono inter_subset_right) hA₀
      (fun w hw => hExp w hw.2) (fun t _ => hRe t) hIm z ⟨hzR, hz⟩
  let J (w : ℂ) : ℂ := -conj w
  let G (w : ℂ) : ℂ := conj (F (J w))
  have hJ (w : ℂ) : (J w).im = w.im := by simp [J]
  have hJN (w : ℂ) : ‖J w‖ = ‖w‖ := by simp [J]
  have hGN (w : ℂ) : ‖G w‖ = ‖F (J w)‖ := by simp [G]
  have hJD : Continuous J := Complex.continuous_conj.neg
  have hDG : DifferentiableOn ℂ G upperRightQuadrant := by
    intro w hw
    have h := (hD (J w) (by rw [hJ]; exact hw.2)).comp (conj w)
      (differentiableAt_id.neg : DifferentiableAt ℂ (fun u : ℂ => -u) (conj w))
    have hd := h.conj_conj
    rw [Complex.conj_conj] at hd
    have hEq : conj ∘ (F ∘ (-id)) ∘ conj = G := by
      funext u
      rfl
    rw [hEq] at hd
    have hg : DifferentiableAt ℂ G w := hd
    exact hg.differentiableWithinAt
  have hCG : ContinuousOn (norm ∘ G) closedUpperRightQuadrant := by
    refine (hC.comp hJD.continuousOn (fun w hw => ?_)).congr (fun w _ => hGN w)
    change 0 ≤ (J w).im
    rw [hJ]
    exact hw.2
  have hJRe (t : ℝ) : J (t : ℂ) = (-t : ℝ) := by simp [J]
  have hJIm (t : ℝ) : J ((t : ℂ) * I) = (t : ℂ) * I := by simp [J]
  have hzJre : 0 ≤ (J z).re := by
    simpa only [J, Complex.neg_re, Complex.conj_re] using neg_nonneg.mpr (le_of_not_ge hzR)
  have hzJim : 0 ≤ (J z).im := by rwa [hJ]
  have hzJ : J z ∈ closedUpperRightQuadrant := ⟨hzJre, hzJim⟩
  have hJJ : J (J z) = z := by simp [J]
  have hB := norm_le_of_quadrant_boundary_and_exponential_growth hDG hCG hA₀
    (fun w hw => by rw [hGN, ← hJN w]; exact hExp _ ((hJ w).symm ▸ hw.2))
    (fun t _ => by rw [hGN, hJRe]; exact hRe (-t))
    (fun t ht => by rw [hGN, hJIm]; exact hIm t ht) (J z) hzJ
  rwa [hGN, hJJ] at hB

/-- The upper half-plane necessity in Krein's Cartwright criterion. The
positive logarithmic Poisson integral and a linear harmonic term majorize
the log modulus. -/
theorem cartwright_has_upper_harmonic_majorant {f : ℂ → ℂ} (hf : IsCartwright f) :
    ∃ m : ℂ → ℝ, HarmonicOnNhd m {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → 0 ≤ m z) ∧
      (∀ z : ℂ, 0 < z.im → Real.log ‖f z‖ ≤ m z) := by
  obtain ⟨A, hA, hG⟩ := hf.2.1
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hAlog : 0 ≤ Real.log A := Real.log_nonneg hA.le
  let m := fun z : ℂ => cartwrightLogPoisson f z + Real.log A * z.im + Real.log A
  have hN (z : ℂ) (hz : 0 < z.im) : 0 ≤ m z :=
    add_nonneg (add_nonneg (cartwrightLogPoisson_nonneg hf hz) (mul_nonneg hAlog hz.le)) hAlog
  refine ⟨m, ?_, hN, fun z hz => ?_⟩
  · intro z hz
    have hAn : AnalyticAt ℂ (fun z : ℂ => (Real.log A : ℂ) * z) z := by fun_prop
    have hL : HarmonicAt (fun z : ℂ => Real.log A * z.im) z := by
      simpa only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero] using hAn.harmonicAt_im
    exact ((harmonicOnNhd_cartwrightLogPoisson hf z hz).add hL).add (harmonicAt_const _)
  by_cases h : f z = 0
  · simpa only [h, norm_zero, Real.log_zero] using hN z hz
  have hp : 0 < ‖f z‖ := norm_pos_iff.mpr h
  have hB := norm_kreinCorrected_le hf hA hG hz.le
  rw [norm_kreinCorrected, closedCartwrightLogPoisson, ite_eq_left hz] at hB
  have hLog := Real.log_le_log (mul_pos (mul_pos hp (Real.exp_pos _)) (Real.exp_pos _)) hB
  rw [Real.log_mul (mul_pos hp (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, neg_mul] at hLog
  dsimp [m]
  linarith

/-- A Cartwright function with no zeros in the open upper half-plane has the
interior upper indicator ray limit. -/
theorem logNorm_scaled_ray_limit_of_cartwright_upper_zero_free {f : ℂ → ℂ}
    (hf : IsCartwright f) (hF : ∀ z : ℂ, 0 < z.im → f z ≠ 0) :
    ∃ a : ℝ, ∀ z : ℂ, 0 < z.im →
      Tendsto (fun R : ℝ => Real.log ‖f ((R : ℂ) * z)‖ / R) atTop (𝓝 (a * z.im)) := by
  obtain ⟨m, hM, hN, hMaj⟩ := cartwright_has_upper_harmonic_majorant hf
  exact logNorm_scaled_ray_limit_of_harmonicMajorant hf.1 hF hM hN hMaj

end SineBetaMom

end
