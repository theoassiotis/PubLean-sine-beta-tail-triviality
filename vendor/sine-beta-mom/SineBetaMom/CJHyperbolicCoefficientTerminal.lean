module

public import SineBetaMom.CJHyperbolicCoefficient
public import SineBetaMom.HaarCircleMoment
import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The inverse boundary coordinate in Fact 30. -/
noncomputable def cjTerminalInverse (v : ℝ) : ℂ := cjHyperbolicInverse 0 v

theorem norm_cjTerminalInverse (v : ℝ) : ‖cjTerminalInverse v‖ = 1 := by
  have h := cjHyperbolicInverse_one_sub_norm_sq 0 v (by norm_num)
  simp only [mul_zero, zero_div] at h
  unfold cjTerminalInverse
  nlinarith [norm_nonneg (cjHyperbolicInverse 0 v)]

theorem cjAffineIncrement_terminal (v : ℝ) :
    cjAffineIncrement (cjTerminalInverse v) = -1 - (v : ℂ) * Complex.I := by
  simpa [cjTerminalInverse] using cjAffineIncrement_inverse 0 v (by norm_num)

theorem cjHyperbolicCoordinates_terminal (v : ℝ) :
    cjHyperbolicCoordinates (cjTerminalInverse v) = (0, v) := by
  exact cjHyperbolicCoordinates_inverse 0 v (by norm_num)

theorem cjTerminalInverse_eq_unitPoint (v : ℝ) :
    cjTerminalInverse v = -unitPoint (2 * Real.arctan v) := by
  have hB : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp [cjTerminalInverse, cjHyperbolicInverse, unitPoint, Complex.exp_re,
      Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
  · simp [cjTerminalInverse, cjHyperbolicInverse, unitPoint, Complex.exp_im,
      Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + v ^ 2)]

theorem hasDerivAt_cjTerminalAngle (v : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.arctan x) (2 / (1 + v ^ 2)) v := by
  convert (Real.hasDerivAt_arctan v).const_mul 2 using 1
  ring

theorem measurable_cjTerminalInverse : Measurable cjTerminalInverse := by
  have h : cjTerminalInverse = fun v => -unitPoint (2 * Real.arctan v) :=
    funext cjTerminalInverse_eq_unitPoint
  rw [h]
  fun_prop

/-- Exact one-dimensional transformed density, including the Haar factor `1/(2π)`. -/
theorem cjThetaTerminalDensity_inverse_mul_jacobian (δ v : ℝ) :
    cjThetaTerminalConstant δ * ‖1 - cjTerminalInverse v‖ ^ (2 * δ) *
      ((2 * Real.pi)⁻¹ * (2 / (1 + v ^ 2))) = cjPearsonDensity (δ + 1) v := by
  have hB : 0 < 1 + v ^ 2 := by positivity
  have hn := Real.rpow_natCast_mul (norm_nonneg (1 - cjTerminalInverse v)) 2 δ
  norm_num only [Nat.cast_ofNat] at hn
  rw [hn, cjTerminalInverse, cjHyperbolicInverse_norm_sub_one_sq 0 v (by norm_num)]
  simp only [add_zero, one_pow, one_mul]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) hB.le]
  have h4 : (4 : ℝ) ^ δ = (2 : ℝ) ^ (2 * δ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold cjThetaTerminalConstant cjPearsonDensity
  rw [h4, show 2 * (δ + 1) - 2 = 2 * δ by ring,
    show 2 * (δ + 1) - 1 = 1 + 2 * δ by ring, add_comm δ 1]
  have hPow : (1 + v ^ 2) ^ (1 + δ) = (1 + v ^ 2) ^ δ * (1 + v ^ 2) := by
    rw [Real.rpow_add hB, Real.rpow_one, mul_comm]
  rw [Real.rpow_neg hB.le, hPow]
  field_simp

theorem image_cjTerminalAngle :
    (fun v : ℝ => 2 * Real.arctan v) '' univ = Ioo (-Real.pi) Real.pi := by
  ext x
  constructor
  · rintro ⟨v, _, rfl⟩
    constructor <;> linarith [Real.arctan_lt_pi_div_two v, Real.neg_pi_div_two_lt_arctan v]
  · intro hx
    refine ⟨Real.tan (x / 2), mem_univ _, ?_⟩
    change 2 * Real.arctan (Real.tan (x / 2)) = x
    rw [Real.arctan_tan (by linarith [hx.1] : -(Real.pi / 2) < x / 2)
      (by linarith [hx.2] : x / 2 < Real.pi / 2)]
    ring

theorem lintegral_cjTerminalAngle (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ) =
      ∫⁻ v : ℝ, ENNReal.ofReal (2 / (1 + v ^ 2)) * f (2 * Real.arctan v) := by
  rw [← image_cjTerminalAngle,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun v _ => (hasDerivAt_cjTerminalAngle v).hasDerivWithinAt)
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left (Real.arctan_mono hxy) (by norm_num))]
  rw [Measure.restrict_univ]

private theorem lintegral_uniformUnitPoint_neg {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂uniformUnitPoint) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, f (-unitPoint θ) := by
  have hneg := measurePreserving_uniformUnitPoint_mul (u := (-1 : ℂ)) (by simp)
  rw [← hneg.lintegral_comp hf]
  rw [uniformUnitPoint, lintegral_map (show Measurable (fun z : ℂ => f (z * -1)) from
      hf.comp hneg.measurable) continuous_unitPoint.measurable,
    uniformAngle, lintegral_smul_measure, angleVolume, angleInterval,
    ← setLIntegral_congr (μ := volume) Ioo_ae_eq_Ico]
  simp only [mul_neg_one, smul_eq_mul]

/-- The boundary coefficient law is the inverse image of Pearson IV(δ+1,0).
No normalization constant is replaced by a total-mass definition. -/
theorem lintegral_cjThetaTerminalLaw (δ : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂cjThetaTerminalLaw δ) =
      ∫⁻ v, f (cjTerminalInverse v) ∂cjPearsonLaw (δ + 1) := by
  have hw : Measurable (fun z : ℂ => ENNReal.ofReal
      (cjThetaTerminalConstant δ * ‖1 - z‖ ^ (2 * δ))) := by fun_prop
  rw [cjThetaTerminalLaw, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_uniformUnitPoint_neg (hw.mul hf), lintegral_cjTerminalAngle]
  rw [cjPearsonLaw, lintegral_withDensity_eq_lintegral_mul _ (by
    unfold cjPearsonDensity
    fun_prop) (show Measurable (fun v => f (cjTerminalInverse v)) from
      hf.comp measurable_cjTerminalInverse)]
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.inv_ne_top.mpr (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0))]
  apply lintegral_congr
  intro v
  rw [← cjTerminalInverse_eq_unitPoint]
  rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos]
  simp only [Pi.mul_apply, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * (2 / (1 + v ^ 2)))]
  congr 1
  congr 1
  rw [mul_comm ((2 * Real.pi)⁻¹ * (2 / (1 + v ^ 2))),
    cjThetaTerminalDensity_inverse_mul_jacobian]

theorem map_cjTerminalInverse (δ : ℝ) :
    (cjPearsonLaw (δ + 1)).map cjTerminalInverse = cjThetaTerminalLaw δ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_cjTerminalInverse, lintegral_cjThetaTerminalLaw δ hf]

theorem cjThetaTerminalLaw_isProbabilityMeasure {δ : ℝ} (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (cjThetaTerminalLaw δ) := by
  have hG₁ : Real.Gamma (1 + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG₂ : Real.Gamma (1 + 2 * δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hC : 0 < cjThetaTerminalConstant δ := by
    unfold cjThetaTerminalConstant
    exact div_pos (sq_pos_of_ne_zero hG₁) (Real.Gamma_pos_of_pos (by positivity))
  have hm : (∫ z, cjThetaTerminalConstant δ * ‖(1 : ℂ) - z‖ ^ (2 * δ)
      ∂uniformUnitPoint) = 1 := by
    rw [integral_const_mul, integral_uniformUnitPoint_norm_one_sub_rpow hδ]
    unfold cjThetaTerminalConstant
    field_simp [hG₁, hG₂]
  have hi : Integrable (fun z : ℂ => cjThetaTerminalConstant δ * ‖1 - z‖ ^ (2 * δ))
      uniformUnitPoint := Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  constructor
  rw [cjThetaTerminalLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun z =>
      mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))), hm, ENNReal.ofReal_one]

theorem cjPearsonLaw_isProbabilityMeasure {m : ℝ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (cjPearsonLaw m) := by
  have hδ : 0 ≤ m - 1 := by linarith
  have h := cjThetaTerminalLaw_isProbabilityMeasure hδ
  rw [← map_cjTerminalInverse, sub_add_cancel] at h
  exact (Measure.isProbabilityMeasure_map_iff measurable_cjTerminalInverse.aemeasurable).1 h

/-- The terminal increment has deterministic real part `-1`. -/
theorem cjAffineIncrement_terminal_real_ae (δ : ℝ) :
    ∀ᵐ z ∂cjThetaTerminalLaw δ, (cjAffineIncrement z).re = -1 := by
  rw [← map_cjTerminalInverse,
    ae_map_iff measurable_cjTerminalInverse.aemeasurable (by
      apply measurableSet_eq_fun _ measurable_const
      unfold cjAffineIncrement
      fun_prop)]
  exact Filter.Eventually.of_forall (fun v => by rw [cjAffineIncrement_terminal]; simp)

/-- The terminal variable `v` has precisely Pearson IV(δ+1,0). -/
theorem map_cjAffineIncrement_terminal_im (δ : ℝ) :
    (cjThetaTerminalLaw δ).map (fun z => -(cjAffineIncrement z).im) =
      cjPearsonLaw (δ + 1) := by
  have hm : Measurable (fun z => -(cjAffineIncrement z).im) := by
    unfold cjAffineIncrement
    fun_prop
  rw [← map_cjTerminalInverse, Measure.map_map hm measurable_cjTerminalInverse]
  have he : (fun z => -(cjAffineIncrement z).im) ∘ cjTerminalInverse = id := by
    funext v
    simp [Function.comp_apply, cjAffineIncrement_terminal]
  rw [he, Measure.map_id]

theorem map_cjHyperbolicCoordinates_terminal (δ : ℝ) :
    (cjThetaTerminalLaw δ).map cjHyperbolicCoordinates =
      (Measure.dirac (0 : ℝ)).prod (cjPearsonLaw (δ + 1)) := by
  have hm : Measurable cjHyperbolicCoordinates := by
    unfold cjHyperbolicCoordinates cjAffineIncrement
    fun_prop
  rw [← map_cjTerminalInverse, Measure.map_map hm measurable_cjTerminalInverse]
  have he : cjHyperbolicCoordinates ∘ cjTerminalInverse = Prod.mk 0 := by
    funext v
    exact cjHyperbolicCoordinates_terminal v
  rw [he, Measure.dirac_prod]

end SineBetaMom

end
