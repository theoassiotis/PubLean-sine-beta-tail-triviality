module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SineBetaMom

/-- Transport a density through a measurable equivalence using its exact
inverse coordinates. -/
theorem map_withDensity_chartEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  apply Measure.ext_of_lintegral
  intro ψ hψ
  have hfs : Measurable (f ∘ e.symm) := hf.comp e.symm.measurable
  rw [lintegral_map hψ e.measurable]
  change (∫⁻ x, (ψ ∘ e) x ∂μ.withDensity f) =
    ∫⁻ y, ψ y ∂(μ.map e).withDensity (f ∘ e.symm)
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (hψ.comp e.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hfs hψ,
    lintegral_map (hfs.mul hψ) e.measurable]
  simp only [Pi.mul_apply, Function.comp_apply, e.symm_apply_apply]

/-- A chart with matching probability densities and an injective derivative
change of variables has the required image law. The normalization supplies
full measure of the image in the target domain. -/
theorem map_chartDensity_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {s t : Set E} (hs : MeasurableSet s)
    {A : E → E} (hm : Measurable A) (hInj : InjOn A s) (hInto : MapsTo A s t)
    {D : E → E →L[ℝ] E} (hDer : ∀ x ∈ s, HasFDerivWithinAt A (D x) s x)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hDensity : ∀ x ∈ s, f x = ENNReal.ofReal |(D x).det| * g (A x))
    [IsProbabilityMeasure ((μ.restrict s).withDensity f)]
    [IsProbabilityMeasure ((μ.restrict t).withDensity g)] :
    ((μ.restrict s).withDensity f).map A = (μ.restrict t).withDensity g := by
  let ν := (μ.restrict s).withDensity f
  let η := (μ.restrict t).withDensity g
  let V := A '' s
  have hV : MeasurableSet V := measurable_image_of_fderivWithin hs hDer hInj
  have hVt : V ⊆ t := hInto.image_subset
  have hR : η.restrict V = (μ.restrict V).withDensity g := by
    rw [show η = (μ.restrict t).withDensity g from rfl, restrict_withDensity hV,
      Measure.restrict_restrict hV, inter_eq_left.mpr hVt]
  have hMap : ν.map A = η.restrict V := by
    rw [hR]
    apply Measure.ext_of_lintegral
    intro ψ hψ
    rw [lintegral_map hψ hm]
    change (∫⁻ x, (ψ ∘ A) x ∂((μ.restrict s).withDensity f)) =
      ∫⁻ y, ψ y ∂((μ.restrict V).withDensity g)
    rw [lintegral_withDensity_eq_lintegral_mul _ hf (hψ.comp hm),
      lintegral_withDensity_eq_lintegral_mul _ hg hψ,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hDer hInj]
    apply setLIntegral_congr_fun hs
    intro x hx
    simp only [Pi.mul_apply, Function.comp_apply, hDensity x hx, mul_assoc]
  let : IsProbabilityMeasure (ν.map A) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hηV : η V = 1 := by
    have h := congrArg (fun ρ : Measure E => ρ univ) hMap
    simpa only [measure_univ, Measure.restrict_apply_univ] using h.symm
  rw [hMap, Measure.restrict_eq_self_of_ae_mem]
  rw [ae_iff]
  exact (measure_compl hV (measure_ne_top η _)).trans (by rw [measure_univ, hηV, tsub_self])

end SineBetaMom

end
