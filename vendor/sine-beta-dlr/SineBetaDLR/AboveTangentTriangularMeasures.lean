module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Filter Set InformationTheory
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A measure with a nonnegative real density. -/
def realDensityMeasure (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem realDensityMeasure_ac (μ : Measure X) (f : X → ℝ) :
    realDensityMeasure μ f ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem integral_realDensityMeasure {μ : Measure X} {f : X → ℝ}
    (hf : AEMeasurable f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (H : X → ℝ) :
    (∫ x, H x ∂realDensityMeasure μ f) = ∫ x, H x * f x ∂μ := by
  rw [realDensityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) H]
  apply integral_congr_ae
  filter_upwards [hf₀] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

theorem integrable_realDensityMeasure_iff {μ : Measure X} {f H : X → ℝ}
    (hf : AEMeasurable f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable H (realDensityMeasure μ f) ↔ Integrable (fun x => H x * f x) μ := by
  rw [realDensityMeasure, integrable_withDensity_iff_integrable_smul₀'
    hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hf₀] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

theorem realDensityMeasure_isProbability {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hMass : (∫ x, f x ∂μ) = 1) :
    IsProbabilityMeasure (realDensityMeasure μ f) := by
  refine ⟨?_⟩
  rw [realDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf₀, hMass, ENNReal.ofReal_one]

theorem realDensityMeasure_ratio {μ : Measure X} {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 < f x) :
    realDensityMeasure μ g =
      realDensityMeasure (realDensityMeasure μ f) (fun x => g x / f x) := by
  unfold realDensityMeasure
  have h : Measurable (fun x => ENNReal.ofReal (g x / f x)) := (hg.div hf).ennreal_ofReal
  rw [← withDensity_mul μ hf.ennreal_ofReal h]
  congr 1
  funext x
  change ENNReal.ofReal (g x) = ENNReal.ofReal (f x) * ENNReal.ofReal (g x / f x)
  rw [← ENNReal.ofReal_mul (hf₀ x).le, mul_div_cancel₀ _ (hf₀ x).ne']

theorem klDiv_realDensityMeasure_eq {μ : Measure X} [IsProbabilityMeasure μ] {r : X → ℝ}
    (hr : Measurable r) (hr₀ : ∀ᵐ x ∂μ, 0 ≤ r x)
    [IsProbabilityMeasure (realDensityMeasure μ r)]
    (hLog : Integrable (fun x => Real.log (r x)) (realDensityMeasure μ r)) :
    klDiv (realDensityMeasure μ r) μ =
      ENNReal.ofReal (∫ x, Real.log (r x) ∂realDensityMeasure μ r) := by
  let ν := realDensityMeasure μ r
  have hAC : ν ≪ μ := realDensityMeasure_ac μ r
  have hAE : llr ν μ =ᵐ[ν] (fun x => Real.log (r x)) :=
    hAC.ae_le (by
      filter_upwards [Measure.rnDeriv_withDensity μ hr.ennreal_ofReal, hr₀] with x hx hx₀
      change Real.log ((ν.rnDeriv μ x).toReal) = Real.log (r x)
      change ν.rnDeriv μ x = ENNReal.ofReal (r x) at hx
      rw [hx, ENNReal.toReal_ofReal hx₀])
  have hLI := (integrable_congr hAE).mpr hLog
  change klDiv ν μ = _
  rw [klDiv_of_ac_of_integrable hAC hLI, integral_congr_ae hAE]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rfl


theorem map_realDensityMeasure_of_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y} (hE : MeasurePreserving e μ ν)
    {f : X → ℝ} (hf : Measurable f) :
    (realDensityMeasure μ f).map e = realDensityMeasure ν (fun y => f (e.symm y)) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, realDensityMeasure, realDensityMeasure,
    withDensity_apply _ (e.measurable hA), withDensity_apply _ hA]
  have h : Measurable (fun y : Y => ENNReal.ofReal (f (e.symm y))) :=
    (hf.comp e.symm.measurable).ennreal_ofReal
  rw [← hE.map_eq, Measure.restrict_map e.measurable hA, lintegral_map h e.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]

end

end SineBetaDLR

end
