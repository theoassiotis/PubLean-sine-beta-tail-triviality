module

public import SineBetaMom.HyperbolicEndpointPearsonDensity
import SineBetaMom.SpectralWeightGammaLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SineBetaMom

private theorem ae_gammaMeasure_rate_one_pos (c : ℝ) : ∀ᵐ g ∂gammaMeasure c 1, 0 < g := by
  rw [gammaMeasure_rate_one_eq_restrict_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The centered Gaussian law at the inverse-gamma variance mixes to the
exact Pearson probability measure on every measurable set. -/
theorem lintegral_gaussianReal_inverseGamma_eq_cjPearsonLaw_apply {c : ℝ} (hc : 0 < c)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ g, gaussianReal 0 (hyperbolicInverseGammaVariance g) S ∂gammaMeasure c 1) =
      cjPearsonLaw (c+1/2) S := by
  let : IsProbabilityMeasure (gammaMeasure c 1) := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  let f (g x : ℝ) := gaussianPDF 0 (hyperbolicInverseGammaVariance g) x
  have hF : Measurable (fun p : ℝ × ℝ => f p.1 p.2) :=
    measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
      ((measurable_hyperbolicInverseGammaVariance.comp measurable_fst).prodMk measurable_snd))
  calc
    _ = ∫⁻ g, (∫⁻ x in S, f g x) ∂gammaMeasure c 1 := by
      apply lintegral_congr_ae
      filter_upwards [ae_gammaMeasure_rate_one_pos c] with g hg
      exact gaussianReal_apply 0 (show hyperbolicInverseGammaVariance g ≠ 0 from
        (Real.toNNReal_pos.mpr (by positivity)).ne') S
    _ = ∫⁻ x in S, ∫⁻ g, f g x ∂gammaMeasure c 1 :=
      lintegral_lintegral_swap (μ := gammaMeasure c 1) (ν := volume.restrict S) (f := f) hF.aemeasurable
    _ = _ := by
      rw [cjPearsonLaw, withDensity_apply _ hS]
      exact lintegral_congr fun x => lintegral_gaussianPDF_inverseGamma_eq_cjPearsonDensity hc x

/-- Multiplying an independent standard real Gaussian by the square root
of a fixed variance gives the centered Gaussian law at that variance. -/
theorem map_scaleStandardGaussian_eq_gaussianReal (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => Real.sqrt (v:ℝ)*z) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  exact Real.sq_sqrt (NNReal.coe_nonneg v)

theorem measurable_inverseGammaNormalScale :
    Measurable (fun p : ℝ × ℝ => Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ) * p.2) :=
  (Real.continuous_sqrt.measurable.comp
    (measurable_hyperbolicInverseGammaVariance.comp measurable_fst).coe_nnreal_real).mul measurable_snd

/-- The exact product pushforward realizing the zero-skew Pearson variable
as a scaled standard normal with independent gamma clock. -/
theorem map_inverseGammaNormalScale_eq_cjPearsonLaw {c : ℝ} (hc : 0 < c) :
    ((gammaMeasure c 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ) * p.2) =
      cjPearsonLaw (c+1/2) := by
  let F (p : ℝ × ℝ) := Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ) * p.2
  have hF : Measurable F := measurable_inverseGammaNormalScale
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS),
    ← lintegral_gaussianReal_inverseGamma_eq_cjPearsonLaw_apply hc hS]
  apply lintegral_congr fun g => ?_
  have hM : Measurable (fun z : ℝ => Real.sqrt (hyperbolicInverseGammaVariance g : ℝ) * z) :=
    hF.comp measurable_prodMk_left
  change (gaussianReal 0 1) ((fun z : ℝ => Real.sqrt (hyperbolicInverseGammaVariance g : ℝ) * z) ⁻¹' S) = _
  rw [← Measure.map_apply hM hS, map_scaleStandardGaussian_eq_gaussianReal]

/-- Equivalently, divide the independent standard normal by `sqrt (2*g)`. -/
theorem map_inverseGammaDivideNormal_eq_cjPearsonLaw {c : ℝ} (hc : 0 < c) :
    ((gammaMeasure c 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => p.2 / Real.sqrt (2*p.1)) = cjPearsonLaw (c+1/2) := by
  have h : (fun p : ℝ × ℝ => p.2 / Real.sqrt (2*p.1)) =
      (fun p : ℝ × ℝ => Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ)*p.2) := by
    funext p
    have hS : Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ) = Real.sqrt ((2*p.1)⁻¹) := by
      simp only [hyperbolicInverseGammaVariance, Real.sqrt, Real.toNNReal_coe]
    rw [hS, Real.sqrt_inv, div_eq_mul_inv, mul_comm]
  rw [h, map_inverseGammaNormalScale_eq_cjPearsonLaw hc]

/-- The exact normalization extends to all Pearson shapes above one half. -/
theorem cjPearsonLaw_isProbabilityMeasure_of_half_lt {m : ℝ} (hm : 1/2 < m) :
    IsProbabilityMeasure (cjPearsonLaw m) := by
  let c := m-1/2
  have hc : 0 < c := sub_pos.mpr hm
  let : IsProbabilityMeasure (gammaMeasure c 1) := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  rw [show m = c+1/2 by dsimp [c]; ring, ← map_inverseGammaNormalScale_eq_cjPearsonLaw hc]
  exact (Measure.isProbabilityMeasure_map_iff measurable_inverseGammaNormalScale.aemeasurable).mpr inferInstance

end SineBetaMom

end
