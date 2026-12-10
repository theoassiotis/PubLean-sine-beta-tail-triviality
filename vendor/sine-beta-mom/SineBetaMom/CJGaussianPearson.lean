module

public import SineBetaMom.CJHyperbolicMomentsPearson
public import SineBetaMom.CJHyperbolicCoefficientTerminal
public import SineBetaMom.ChartDensityChange
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SineBetaMom

/-- Density of the Pearson increment after multiplication by `sqrt (2*s)`.
The order of arguments keeps the fixed tilt `δ` separate from the real shape `s`. -/
noncomputable def cjGaussianPearsonDensity (δ s x : ℝ) : ℝ :=
  (Real.sqrt (2 * s))⁻¹ * cjPearsonDensity (s + δ + 1) (x / Real.sqrt (2 * s))

noncomputable def cjGaussianPearsonLaw (δ s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (cjGaussianPearsonDensity δ s x))

theorem measurable_cjGaussianPearsonDensity (δ s : ℝ) :
    Measurable (cjGaussianPearsonDensity δ s) := by
  unfold cjGaussianPearsonDensity cjPearsonDensity
  fun_prop

/-- Exact image law, including the Jacobian `1/sqrt(2*s)`. -/
theorem map_cjPearsonLaw_gaussianScale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (cjPearsonLaw (s + δ + 1)).map (fun u => Real.sqrt (2 * s) * u) =
      cjGaussianPearsonLaw δ s := by
  have hA : 0 < Real.sqrt (2 * s) := Real.sqrt_pos.2 (by positivity)
  let e := MeasurableEquiv.mulLeft₀ (Real.sqrt (2 * s)) hA.ne'
  have hMeas : Measurable (fun x => ENNReal.ofReal (cjPearsonDensity (s + δ + 1) x)) := by
    unfold cjPearsonDensity
    fun_prop
  have hMap := map_withDensity_chartEquiv e volume hMeas
  change (volume.withDensity (fun x => ENNReal.ofReal (cjPearsonDensity (s + δ + 1) x))).map e = _
  rw [hMap]
  have hVol : volume.map e = ENNReal.ofReal (Real.sqrt (2 * s))⁻¹ • volume := by
    simpa only [e, MeasurableEquiv.coe_mulLeft₀, abs_of_pos (inv_pos.2 hA)] using
      Real.map_volume_mul_left hA.ne'
  rw [hVol, withDensity_smul_measure]
  rw [← withDensity_smul _ (hMeas.comp e.symm.measurable)]
  apply congrArg (volume.withDensity)
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    ENNReal.ofReal_mul (inv_nonneg.2 hA.le), cjGaussianPearsonDensity,
    e, MeasurableEquiv.symm_mulLeft₀, MeasurableEquiv.coe_mulLeft₀]
  congr 1
  rw [div_eq_mul_inv, mul_comm x]

theorem measurePreserving_cjGaussianPearsonScale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    MeasurePreserving (fun u => Real.sqrt (2 * s) * u)
      (cjPearsonLaw (s + δ + 1)) (cjGaussianPearsonLaw δ s) :=
  ⟨by fun_prop, map_cjPearsonLaw_gaussianScale hs δ⟩

theorem cjGaussianPearsonLaw_isProbabilityMeasure {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) : IsProbabilityMeasure (cjGaussianPearsonLaw δ s) := by
  let _ := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ s + δ + 1 by linarith)
  rw [← map_cjPearsonLaw_gaussianScale hs δ]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Duplication puts the Pearson normalization into the gamma-ratio form
needed for the Gaussian limit. -/
theorem cjPearsonDensity_gamma_ratio {m : ℝ} (hm : 1 / 2 < m) (x : ℝ) :
    cjPearsonDensity m x =
      (Real.Gamma m / (Real.sqrt Real.pi * Real.Gamma (m - 1 / 2))) *
        (1 + x ^ (2 : ℕ)) ^ (-m) := by
  have hDup := Real.Gamma_mul_Gamma_add_half (m - 1 / 2)
  rw [show m - 1 / 2 + 1 / 2 = m by ring,
    show 2 * (m - 1 / 2) = 2 * m - 1 by ring,
    show 1 - (2 * m - 1) = -(2 * m - 2) by ring] at hDup
  have hD : (2 : ℝ) ^ (2 * m - 2) * Real.Gamma m * Real.Gamma (m - 1 / 2) =
      Real.Gamma (2 * m - 1) * Real.sqrt Real.pi := by
    calc
      _ = (2 : ℝ) ^ (2 * m - 2) * (Real.Gamma (m - 1 / 2) * Real.Gamma m) := by ring
      _ = (2 : ℝ) ^ (2 * m - 2) *
          (Real.Gamma (2 * m - 1) * (2 : ℝ) ^ (-(2 * m - 2)) * Real.sqrt Real.pi) := by rw [hDup]
      _ = _ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * m - 2)).ne']
  unfold cjPearsonDensity
  congr 1
  have hg : 0 < Real.Gamma (m - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg' : 0 < Real.Gamma (2 * m - 1) := Real.Gamma_pos_of_pos (by linarith)
  field_simp [hg.ne', hg'.ne', Real.pi_ne_zero, (Real.sqrt_pos.2 Real.pi_pos).ne']
  rw [show 2 * (m - 1) = 2 * m - 2 by ring,
    show (2 * m - 1) / 2 = m - 1 / 2 by ring]
  apply (eq_div_iff hg.ne').2
  calc
    _ = ((2 : ℝ) ^ (2 * m - 2) * Real.Gamma m * Real.Gamma (m - 1 / 2)) * Real.sqrt Real.pi := by ring
    _ = (Real.Gamma (2 * m - 1) * Real.sqrt Real.pi) * Real.sqrt Real.pi := by rw [hD]
    _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt Real.pi_pos.le]; ring

theorem cjGaussianPearsonDensity_nonneg {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) (x : ℝ) :
    0 ≤ cjGaussianPearsonDensity δ s x := by
  unfold cjGaussianPearsonDensity
  rw [cjPearsonDensity_gamma_ratio (by linarith)]
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le))
      (Real.rpow_nonneg (by positivity) _))

/-- Normalization as a Lebesgue density, in the form used by overlap couplings. -/
theorem lintegral_cjGaussianPearsonDensity {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫⁻ x : ℝ, ENNReal.ofReal (cjGaussianPearsonDensity δ s x)) = 1 := by
  let _ := cjGaussianPearsonLaw_isProbabilityMeasure hδ hs
  have h := withDensity_apply (μ := (volume : Measure ℝ)) (fun x : ℝ => ENNReal.ofReal (cjGaussianPearsonDensity δ s x)) MeasurableSet.univ
  calc
    _ = cjGaussianPearsonLaw δ s univ := by
      simpa only [Measure.restrict_univ, cjGaussianPearsonLaw] using h.symm
    _ = 1 := measure_univ

theorem integrable_cjGaussianPearsonDensity {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    Integrable (cjGaussianPearsonDensity δ s) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (measurable_cjGaussianPearsonDensity δ s).ennreal_ofReal.aemeasurable
    (by rw [lintegral_cjGaussianPearsonDensity hδ hs]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (cjGaussianPearsonDensity_nonneg hδ hs _)] using h

theorem integral_cjGaussianPearsonDensity {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ x : ℝ, cjGaussianPearsonDensity δ s x) = 1 := by
  have h := lintegral_cjGaussianPearsonDensity hδ hs
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cjGaussianPearsonDensity hδ hs)
    (ae_of_all _ (cjGaussianPearsonDensity_nonneg hδ hs)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (cjGaussianPearsonDensity_nonneg hδ hs)) zero_le_one).mp h

end SineBetaMom

end
