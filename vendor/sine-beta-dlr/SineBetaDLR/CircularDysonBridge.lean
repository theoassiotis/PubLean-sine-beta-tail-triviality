module

public import SineBetaDLR.CircularRotation
public import CBetaE.DysonNormalization
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open CBetaE Finset MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

def angleToTurns : CircularAngle ≃+ Angle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

theorem fourier_angleToTurns (m : ℤ) (θ : CircularAngle) :
    fourier m (angleToTurns θ) = fourier m θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    change fourier m ((r * ((2 * Real.pi)⁻¹ * 1) : ℝ) : Angle) =
      fourier m (r : CircularAngle)
    rw [fourier_coe_apply, fourier_coe_apply]
    congr 1
    simp only [mul_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one, div_one]
    push_cast
    ring

private theorem measurePreserving_angleToTurns :
    MeasurePreserving angleToTurns circularAngleHaar angleMeasure := by
  have hcont : Continuous angleToTurns := AddCircle.continuous_equivAddCircle _ _ _ _
  have hcont_inv : Continuous angleToTurns.symm :=
    (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero).symm.continuous
  have hC : circularAngleHaar = (AddCircle.haarAddCircle : Measure CircularAngle) := by
    rw [circularAngleHaar, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  let : circularAngleHaar.IsAddHaarMeasure := hC ▸ inferInstanceAs
    ((AddCircle.haarAddCircle : Measure CircularAngle).IsAddHaarMeasure)
  let : (circularAngleHaar.map angleToTurns).IsAddHaarMeasure :=
    angleToTurns.isAddHaarMeasure_map circularAngleHaar hcont hcont_inv
  let : IsProbabilityMeasure (circularAngleHaar.map angleToTurns) :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).mpr inferInstance
  let : angleMeasure.IsAddHaarMeasure := inferInstanceAs
    ((AddCircle.haarAddCircle : Measure Angle).IsAddHaarMeasure)
  refine ⟨hcont.measurable, ?_⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

def tupleToTurns {N : ℕ} (θ : Fin N → CircularAngle) : Fin N → Angle :=
  fun i => angleToTurns (θ i)

theorem measurePreserving_tupleToTurns (N : ℕ) :
    MeasurePreserving (tupleToTurns (N := N)) (circularTorusHaar N) (torusMeasure N) :=
  measurePreserving_pi (fun _ => circularAngleHaar) (fun _ => angleMeasure)
    (fun _ => measurePreserving_angleToTurns)

theorem unitPoint_angleToTurns (θ : CircularAngle) :
    unitPoint (angleToTurns θ) = (AddCircle.toCircle θ : ℂ) := by
  rw [unitPoint, fourier_angleToTurns, fourier_one]

theorem cbetaDensity_tupleToTurns {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (θ : Fin N → CircularAngle) :
    ENNReal.ofReal (cbetaDensity β hβ (tupleToTurns θ)) =
      ENNReal.ofReal (cbetaNormalization N β) * circularTorusWeight β θ := by
  simp only [cbetaDensity, tupleToTurns, unitPoint_angleToTurns, circularTorusWeight]
  rw [ENNReal.ofReal_mul (cbetaNormalization_pos N hβ).le]

private theorem lintegral_ofReal_cbetaDensity (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∫⁻ θ : Fin N → Angle, ENNReal.ofReal (cbetaDensity β hβ θ) ∂torusMeasure N) = 1 := by
  have hIntegrable := (continuous_cbetaDensity (N := N) hβ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _ : HasCompactSupport (cbetaDensity (N := N) β hβ))
    (μ := torusMeasure N)
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (Filter.Eventually.of_forall (cbetaDensity_nonneg hβ)), integral_cbetaDensity N hβ,
    ENNReal.ofReal_one]

/-- Dyson's normalization in the radians convention of the circular Gibbs law. -/
theorem circularTorusPartition_eq_inv_cbetaNormalization {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (∫⁻ θ, circularTorusWeight β θ ∂circularTorusHaar N) =
      (ENNReal.ofReal (cbetaNormalization N β))⁻¹ := by
  let c := ENNReal.ofReal (cbetaNormalization N β)
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (cbetaNormalization_pos N hβ)).ne'
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD : Measurable (fun θ : Fin N → Angle => ENNReal.ofReal (cbetaDensity β hβ θ)) :=
    (continuous_cbetaDensity hβ).measurable.ennreal_ofReal
  have h := (measurePreserving_tupleToTurns N).lintegral_comp hD
  simp_rw [cbetaDensity_tupleToTurns hβ] at h
  rw [lintegral_const_mul _ (measurable_circularTorusWeight β),
    lintegral_ofReal_cbetaDensity N hβ] at h
  have h' := congrArg (fun z : ℝ≥0∞ => c⁻¹ * z) h
  change c⁻¹ * (c * ∫⁻ θ, circularTorusWeight β θ ∂circularTorusHaar N) = c⁻¹ * 1 at h'
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hcTop, one_mul, mul_one] at h'

/-- The native CβE distribution in turns is the exact pushforward of the
labelled radians Gibbs law on the torus. -/
theorem circularAngleLaw_map_tupleToTurns {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (circularAngleLaw β N).map tupleToTurns =
      (torusMeasure N).withDensity (fun θ => ENNReal.ofReal (cbetaDensity β hβ θ)) := by
  let D (θ : Fin N → Angle) := ENNReal.ofReal (cbetaDensity β hβ θ)
  let c := ENNReal.ofReal (cbetaNormalization N β)
  have hD : Measurable D := (continuous_cbetaDensity hβ).measurable.ennreal_ofReal
  have hF := measurePreserving_tupleToTurns N
  rw [circularAngleLaw_eq_normalized_density, circularTorusPartition_eq_inv_cbetaNormalization hβ,
    inv_inv, ← withDensity_smul _ (measurable_circularTorusWeight β)]
  have hw : c • (circularTorusWeight (N := N) β) = D ∘ tupleToTurns :=
    funext (fun θ => (cbetaDensity_tupleToTurns hβ θ).symm)
  rw [hw]
  ext s hs
  rw [Measure.map_apply hF.measurable hs, withDensity_apply _ (hs.preimage hF.measurable),
    withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hF.measurable), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ θ, s.indicator D (tupleToTurns θ) ∂circularTorusHaar N := by
      apply lintegral_congr
      intro θ
      by_cases h : tupleToTurns θ ∈ s <;> simp [h]
    _ = _ := hF.lintegral_comp (hD.indicator hs)

end

end SineBetaDLR

end
