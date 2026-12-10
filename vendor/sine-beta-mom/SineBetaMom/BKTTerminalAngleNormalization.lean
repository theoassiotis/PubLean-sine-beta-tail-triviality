module

public import SineBetaMom.PhaseNormalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem norm_one_sub_unitPoint_sq (θ : ℝ) :
    ‖(1 : ℂ) - unitPoint θ‖^2 = 2*(1-Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.normSq_eq_norm_sq (unitPoint θ), norm_unitPoint]
  have hRe : (unitPoint θ).re = Real.cos θ := by
    simp [unitPoint, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [hRe]
  ring

private theorem norm_one_sub_unitPoint_rpow (a θ : ℝ) :
    ‖(1 : ℂ) - unitPoint θ‖^(2*a) = (2:ℝ)^a * (1-Real.cos θ)^a := by
  rw [Real.rpow_mul (norm_nonneg _) 2 a, Real.rpow_two, norm_one_sub_unitPoint_sq,
    Real.mul_rpow (by norm_num) (sub_nonneg.mpr (Real.cos_le_one θ))]

/-- The normalized cosine form of the terminal angle law uses the
literal period integral on the same principal angular chart. -/
theorem terminalLaw_eq_withDensity_normalized_cosine {a : ℝ} (ha : 0 < a) :
    terminalLaw a = (volume.restrict (Ico (0:ℝ) (2*Real.pi))).withDensity (fun θ =>
      ENNReal.ofReal ((1-Real.cos θ)^a /
        (∫ t in Ico (0:ℝ) (2*Real.pi), (1-Real.cos t)^a))) := by
  let μ : Measure ℝ := volume.restrict (Ico (0:ℝ) (2*Real.pi))
  let f (θ : ℝ) := (1-Real.cos θ)^a
  let c : ℝ := (2*Real.pi)⁻¹ * Real.Gamma (1+a)^2 / Real.Gamma (1+2*a) * (2:ℝ)^a
  have hf : Measurable f := by unfold f; fun_prop
  have hf₀ (θ : ℝ) : 0 ≤ f θ := Real.rpow_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) _
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hLaw : terminalLaw a = μ.withDensity (fun θ => ENNReal.ofReal (c*f θ)) := by
    unfold terminalLaw
    apply congrArg (fun w : ℝ → ℝ≥0∞ => μ.withDensity w)
    funext θ
    rw [norm_one_sub_unitPoint_rpow]
    apply congrArg ENNReal.ofReal
    dsimp only [c, f]
    ring
  let : IsProbabilityMeasure (terminalLaw a) := terminalLaw_isProbabilityMeasure ha.le
  have hMass : (μ.withDensity (fun θ => ENNReal.ofReal (c*f θ))) univ = 1 := by
    rw [← hLaw, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  have hOne : (∫ θ, c*f θ ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun θ => mul_nonneg hc₀ (hf₀ θ))
      (hf.const_mul c).aestronglyMeasurable, hMass, ENNReal.toReal_one]
  let Z := ∫ θ, f θ ∂μ
  have hCZ : c*Z = 1 := by simpa only [integral_const_mul] using hOne
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hCZ
    exact zero_ne_one hCZ
  have hInv : c = Z⁻¹ := by simpa only [one_div] using (eq_div_iff hZ).mpr hCZ
  rw [hLaw]
  apply congrArg (fun w : ℝ → ℝ≥0∞ => μ.withDensity w)
  funext θ
  apply congrArg ENNReal.ofReal
  change c*f θ = f θ/Z
  rw [hInv, div_eq_mul_inv, mul_comm]

/-- Moving the period endpoints leaves the normalizing integral unchanged. -/
theorem terminalLaw_eq_withDensity_normalized_cosine_Ioc {a : ℝ} (ha : 0 < a) :
    terminalLaw a = (volume.restrict (Ico (0:ℝ) (2*Real.pi))).withDensity (fun θ =>
      ENNReal.ofReal ((1-Real.cos θ)^a /
        (∫ t in Ioc (0:ℝ) (2*Real.pi), (1-Real.cos t)^a))) := by
  rw [← integral_Ico_eq_integral_Ioc]
  exact terminalLaw_eq_withDensity_normalized_cosine ha

/-- The normalization may also be written as the interval integral. -/
theorem terminalLaw_eq_withDensity_normalized_cosine_interval {a : ℝ} (ha : 0 < a) :
    terminalLaw a = (volume.restrict (Ico (0:ℝ) (2*Real.pi))).withDensity (fun θ =>
      ENNReal.ofReal ((1-Real.cos θ)^a /
        (∫ t in (0:ℝ)..2*Real.pi, (1-Real.cos t)^a))) := by
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  exact terminalLaw_eq_withDensity_normalized_cosine_Ioc ha

end SineBetaMom

end
