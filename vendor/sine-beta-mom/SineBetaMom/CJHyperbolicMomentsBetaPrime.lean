module

public import SineBetaMom.CJHyperbolicCoefficient
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem cj_integral_beta_kernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)) = beta s t := by
  have h : Complex.betaIntegral (s : ℂ) (t : ℂ) =
      ↑(∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  rw [beta_eq_betaIntegralReal s t hs ht, h, Complex.ofReal_re]

private theorem cj_image_betaPrimeChart :
    (fun x : ℝ => x / (1 - x)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy
    change 0 < y at hy
    have h : 0 < 1 + y := by linarith
    refine ⟨y / (1 + y), ⟨div_pos hy h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
    field_simp
    ring

private theorem cj_hasDerivAt_betaPrimeChart {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - x) ^ 2) x := by
  convert (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) (sub_pos.mpr hx).ne' using 1
  · funext y
    rfl
  · simp only [id_eq, one_mul, mul_neg_one, sub_neg_eq_add]
    congr 1
    ring

private theorem cj_mono_betaPrimeChart : MonotoneOn (fun x : ℝ => x / (1 - x)) (Ioo 0 1) := by
  intro x hx y hy hxy
  apply (div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2
  nlinarith

private theorem cj_betaPrime_kernel_chart (s t x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 / (1 - x) ^ 2) * ((x / (1 - x)) ^ (s - 1) *
      (1 + x / (1 - x)) ^ (-(s + t))) = x ^ (s - 1) * (1 - x) ^ (t - 1) := by
  have hD : 0 < 1 - x := sub_pos.mpr hx.2
  have he : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  rw [Real.div_rpow hx.1.le hD.le, he,
    Real.div_rpow zero_le_one hD.le, Real.one_rpow, Real.rpow_neg hD.le]
  simp only [one_div, inv_inv]
  have hPow : (1 - x) ^ (s + t) = (1 - x) ^ 2 * (1 - x) ^ (s - 1) * (1 - x) ^ (t - 1) := by
    rw [← Real.rpow_natCast (1 - x) 2, ← Real.rpow_add hD, ← Real.rpow_add hD]
    congr 1
    ring
  rw [hPow]
  field_simp [(Real.rpow_pos_of_pos hD (s - 1)).ne']

/-- The beta-prime kernel integral, with its full positive parameter range. -/
theorem integral_cjBetaPrime_kernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ y in Ioi (0 : ℝ), y ^ (s - 1) * (1 + y) ^ (-(s + t))) = beta s t := by
  rw [← cj_image_betaPrimeChart,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun x hx => (cj_hasDerivAt_betaPrimeChart hx.2).hasDerivWithinAt) cj_mono_betaPrimeChart]
  rw [← cj_integral_beta_kernel hs ht]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  exact cj_betaPrime_kernel_chart s t x hx

private theorem cjBetaPrime_constant_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < Real.Gamma (s + t) / (Real.Gamma s * Real.Gamma t) :=
  div_pos (Real.Gamma_pos_of_pos (add_pos hs ht))
    (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))

theorem integral_cjBetaPrime_density {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ y in Ioi (0 : ℝ), cjBetaPrimeDensity s t y) = 1 := by
  unfold cjBetaPrimeDensity
  simp_rw [mul_assoc, integral_const_mul]
  rw [integral_cjBetaPrime_kernel hs ht]
  unfold beta
  field_simp [(Real.Gamma_pos_of_pos hs).ne', (Real.Gamma_pos_of_pos ht).ne',
    (Real.Gamma_pos_of_pos (add_pos hs ht)).ne']

theorem cjBetaPrimeLaw_isProbabilityMeasure {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsProbabilityMeasure (cjBetaPrimeLaw s t) := by
  have hi : Integrable (cjBetaPrimeDensity s t) (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [integral_cjBetaPrime_density hs ht]; norm_num)
  constructor
  rw [cjBetaPrimeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy =>
      by
        change 0 < y at hy
        unfold cjBetaPrimeDensity
        positivity [cjBetaPrime_constant_pos hs ht])),
    integral_cjBetaPrime_density hs ht, ENNReal.ofReal_one]

/-- Li--Valkó arXiv:2108.11039v1, Fact 31: exact real beta-prime moments. -/
theorem integral_cjBetaPrime_rpow {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) :
    (∫ y, y ^ r ∂cjBetaPrimeLaw s t) =
      Real.Gamma (s + r) * Real.Gamma (t - r) / (Real.Gamma s * Real.Gamma t) := by
  have hsr : 0 < s + r := by linarith
  have htr : 0 < t - r := by linarith
  have hM : Measurable (fun y => ENNReal.ofReal (cjBetaPrimeDensity s t y)) := by
    unfold cjBetaPrimeDensity
    fun_prop
  rw [cjBetaPrimeLaw, integral_withDensity_eq_integral_toReal_smul hM
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ y in Ioi (0 : ℝ), ENNReal.toReal (ENNReal.ofReal (cjBetaPrimeDensity s t y)) • y ^ r) =
      (Real.Gamma (s + t) / (Real.Gamma s * Real.Gamma t)) *
        ∫ y in Ioi (0 : ℝ), y ^ ((s + r) - 1) * (1 + y) ^ (-((s + r) + (t - r))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change 0 < y at hy
    have hd : 0 ≤ cjBetaPrimeDensity s t y := by
      unfold cjBetaPrimeDensity
      positivity [cjBetaPrime_constant_pos hs ht]
    dsimp only
    rw [ENNReal.toReal_ofReal hd, smul_eq_mul]
    unfold cjBetaPrimeDensity
    rw [show (s + r) + (t - r) = s + t by ring]
    rw [show y ^ (s + r - 1) = y ^ (s - 1) * y ^ r by
      rw [← Real.rpow_add hy]; congr 1; ring]
    ring
  rw [he, integral_cjBetaPrime_kernel hsr htr]
  unfold beta
  rw [show s + r + (t - r) = s + t by ring]
  field_simp [(Real.Gamma_pos_of_pos (add_pos hs ht)).ne']

theorem integrable_cjBetaPrime_rpow {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) : Integrable (fun y => y ^ r) (cjBetaPrimeLaw s t) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_cjBetaPrime_rpow hs ht hr₁ hr₂]
  exact (div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith : 0 < s + r))
      (Real.Gamma_pos_of_pos (by linarith : 0 < t - r)))
    (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))).ne'

/-- Successive admissible real moments satisfy the exact beta-prime recurrence. -/
theorem integral_cjBetaPrime_rpow_add_one {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr : -s < r) (hrt : r + 1 < t) :
    (∫ y, y ^ (r + 1) ∂cjBetaPrimeLaw s t) =
      (s + r) / (t - r - 1) * ∫ y, y ^ r ∂cjBetaPrimeLaw s t := by
  have hsr : 0 < s + r := by linarith
  have htr : 0 < t - r - 1 := by linarith
  rw [integral_cjBetaPrime_rpow hs ht (by linarith) hrt,
    integral_cjBetaPrime_rpow hs ht hr (by linarith)]
  rw [show s + (r + 1) = (s + r) + 1 by ring, Real.Gamma_add_one hsr.ne',
    show t - (r + 1) = t - r - 1 by ring,
    show t - r = (t - r - 1) + 1 by ring, Real.Gamma_add_one htr.ne']
  simp only [sub_add_cancel]
  field_simp [htr.ne']

/-- Integer beta-prime moments as a finite product, useful for moment bounds. -/
theorem integral_cjBetaPrime_pow {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (k : ℕ) (hk : (k : ℝ) < t) :
    (∫ y, y ^ k ∂cjBetaPrimeLaw s t) =
      ∏ i ∈ Finset.range k, (s + (i : ℝ)) / (t - (i : ℝ) - 1) := by
  let := cjBetaPrimeLaw_isProbabilityMeasure hs ht
  induction k with
  | zero => simp
  | succ k ih =>
      have hks : (k : ℝ) + 1 < t := by simpa only [Nat.cast_succ] using hk
      have hk' : (k : ℝ) < t := by linarith
      have h := integral_cjBetaPrime_rpow_add_one hs ht
        (r := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hks
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp] at h
      simp only [Real.rpow_natCast] at h
      rw [h, ih hk', Finset.prod_range_succ]
      ring

theorem integrable_cjBetaPrime_pow {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (k : ℕ) (hk : (k : ℝ) < t) : Integrable (fun y => y ^ k) (cjBetaPrimeLaw s t) := by
  simpa only [Real.rpow_natCast] using
    (integrable_cjBetaPrime_rpow hs ht (r := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk)

/-- The same exact formula as an exponential moment of the logarithmic step. -/
theorem integral_cjBetaPrime_exp_log {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) :
    (∫ y, Real.exp (r * Real.log y) ∂cjBetaPrimeLaw s t) =
      Real.Gamma (s + r) * Real.Gamma (t - r) / (Real.Gamma s * Real.Gamma t) := by
  rw [← integral_cjBetaPrime_rpow hs ht hr₁ hr₂]
  apply integral_congr_ae
  have hac : cjBetaPrimeLaw s t ≪ volume.restrict (Ioi (0 : ℝ)) :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (ae_restrict_mem measurableSet_Ioi)] with y hy
  rw [Real.rpow_def_of_pos hy, mul_comm]

/-- Exact cumulant expression used before the path-bound Gamma asymptotics. -/
theorem log_integral_cjBetaPrime_rpow {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) :
    Real.log (∫ y, y ^ r ∂cjBetaPrimeLaw s t) =
      Real.log (Real.Gamma (s + r)) + Real.log (Real.Gamma (t - r)) -
        Real.log (Real.Gamma s) - Real.log (Real.Gamma t) := by
  have hsG := (Real.Gamma_pos_of_pos hs).ne'
  have htG := (Real.Gamma_pos_of_pos ht).ne'
  have hsr := (Real.Gamma_pos_of_pos (by linarith : 0 < s + r)).ne'
  have htr := (Real.Gamma_pos_of_pos (by linarith : 0 < t - r)).ne'
  rw [integral_cjBetaPrime_rpow hs ht hr₁ hr₂, Real.log_div (mul_ne_zero hsr htr) (mul_ne_zero hsG htG),
    Real.log_mul hsr htr, Real.log_mul hsG htG]
  ring

end SineBetaMom

end
