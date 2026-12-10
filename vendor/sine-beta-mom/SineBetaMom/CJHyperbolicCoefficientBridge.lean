module

public import SineBetaMom.CJHyperbolicCoefficientLaw
public import SineBetaMom.CJHyperbolicCoefficientTerminal
public import SineBetaMom.VerblunskyMixedExact

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace SineBetaMom

/-- The mass of the real symmetric tilt of the isotropic disk law whose
radial beta parameter is `a/2`. This is evaluated, not defined by integration. -/
noncomputable def cjThetaTiltMass (a δ : ℝ) : ℝ :=
  Real.Gamma (1 + a / 2) * Real.Gamma (1 + a / 2 + 2 * δ) /
    Real.Gamma (1 + a / 2 + δ) ^ 2

theorem cjThetaTiltMass_pos {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    0 < cjThetaTiltMass a δ := by
  unfold cjThetaTiltMass
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))

theorem integral_verblunsky_cjTheta_tilt {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (j : ℕ) :
    (∫ z, ‖(1 : ℂ) - z‖ ^ (2 * δ) ∂verblunskyLaw β j) =
      cjThetaTiltMass (β * ((j : ℝ) + 1)) δ := by
  rw [integral_verblunsky_norm_rpow_eq_of_mixedTransform verblunskyMixedTransform hβ j
    (by positivity : 0 ≤ 2 * δ)]
  unfold coefficientGammaTransform cjThetaTiltMass
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
  rw [show ((2 * δ : ℝ) : ℂ) / 2 = (δ : ℂ) by push_cast; ring]
  simp only [← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    ← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

theorem cjThetaConstant_eq_tilt {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    cjThetaConstant a δ = (a / 2 / Real.pi) / cjThetaTiltMass a δ := by
  have hΓ : Real.Gamma (a / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓδ : Real.Gamma (1 + a / 2 + δ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2δ : Real.Gamma (1 + a / 2 + 2 * δ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold cjThetaConstant cjThetaTiltMass
  rw [show 1 + a / 2 = a / 2 + 1 by ring, Real.Gamma_add_one (by positivity : a / 2 ≠ 0)]
  rw [show a / 2 + δ + 1 = a / 2 + 1 + δ by ring,
    show a / 2 + 2 * δ + 1 = a / 2 + 1 + 2 * δ by ring] at *
  field_simp [hΓ, hΓδ, hΓ2δ]

/-- Exact connection to this project's existing coefficient law. Its squared
radius is Beta(1,β(j+1)/2); hence the source's parameter is `a=β(j+1)`. -/
theorem cjThetaLaw_eq_verblunsky_tilt {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (j : ℕ) :
    cjThetaLaw (β * ((j : ℝ) + 1)) δ =
      (verblunskyLaw β j).withDensity (fun z => ENNReal.ofReal
        (‖(1 : ℂ) - z‖ ^ (2 * δ) / cjThetaTiltMass (β * ((j : ℝ) + 1)) δ)) := by
  let a := β * ((j : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 < cjThetaTiltMass a δ := cjThetaTiltMass_pos ha.le hδ
  have hw : Measurable (fun z => ENNReal.ofReal
      (‖(1 : ℂ) - z‖ ^ (2 * δ) / cjThetaTiltMass a δ)) := by fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [cjThetaLaw, lintegral_withDensity_eq_lintegral_mul _ (by
      unfold cjThetaDensity
      fun_prop) hf,
    lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_verblunskyLaw_disk β hβ j (hw.mul hf)]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro z hz
  have hbase : 0 ≤ 1 - ‖z‖ ^ 2 := by
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [norm_nonneg z]
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ β * ((j : ℝ) + 1) / 2 / Real.pi * (1 - ‖z‖ ^ 2) ^ (β * ((j : ℝ) + 1) / 2 - 1))]
  congr 1
  congr 1
  unfold cjThetaDensity
  rw [cjThetaConstant_eq_tilt ha hδ]
  dsimp [a]
  ring

theorem cjThetaLaw_isProbabilityMeasure {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (cjThetaLaw a δ) := by
  have hM : 0 < cjThetaTiltMass a δ := cjThetaTiltMass_pos ha.le hδ
  have hm := integral_verblunsky_cjTheta_tilt ha hδ 0
  norm_num only [Nat.cast_zero, zero_add, mul_one] at hm
  have hi : Integrable (fun z : ℂ => ‖1 - z‖ ^ (2 * δ)) (verblunskyLaw a 0) :=
    Integrable.of_integral_ne_zero (by rw [hm]; exact hM.ne')
  have hLaw := cjThetaLaw_eq_verblunsky_tilt ha hδ 0
  norm_num only [Nat.cast_zero, zero_add, mul_one] at hLaw
  rw [hLaw]
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Filter.Eventually.of_forall fun z =>
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hM.le),
    integral_div, hm, div_self hM.ne', ENNReal.ofReal_one]

end SineBetaMom

end
