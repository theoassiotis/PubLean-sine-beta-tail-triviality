module

public import SineBetaTailTriviality.ShiftJacobian
public import SineBetaTailTriviality.Extremality
public import SineBetaTailTriviality.KernelTransport
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Push a density pulled back by a measurable map. -/
theorem map_withDensity_comp_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} (hg : Measurable g) {r : Y → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity (r ∘ g)).map g = (μ.map g).withDensity r := by
  ext A hA
  rw [Measure.map_apply hg hA, withDensity_apply _ (hg hA), withDensity_apply _ hA,
    ← lintegral_indicator (hg hA), ← lintegral_indicator hA,
    lintegral_map (hr.indicator hA) hg]
  apply lintegral_congr
  intro x
  by_cases hx : g x ∈ A
  · rw [indicator_of_mem (show x ∈ g ⁻¹' A from hx), indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (show x ∉ g ⁻¹' A from hx), indicator_of_notMem hx]

/-- Identify a conditional RN derivative in coordinates with an a.e. measurable left inverse. -/
theorem ae_density_eq_of_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SigmaFinite μ] {g : X → Y} (hg : Measurable g)
    {s : Y → X} (hs : Measurable s) (hInverse : s ∘ g =ᵐ[μ] id)
    {p : X → ℝ≥0∞} {r : Y → ℝ≥0∞} (hp : Measurable p) (hr : Measurable r)
    (hMap : (μ.withDensity p).map g = (μ.map g).withDensity r) :
    p =ᵐ[μ] r ∘ g := by
  rw [← map_withDensity_comp_measurable μ hg hr] at hMap
  have h := congrArg (Measure.map s) hMap
  simp only [Measure.map_map hs hg] at h
  have hId (w : X → ℝ≥0∞) : (μ.withDensity w).map (s ∘ g) = μ.withDensity w := by
    rw [Measure.map_congr ((withDensity_absolutelyContinuous μ w).ae_le hInverse), Measure.map_id]
  rw [hId, hId] at h
  exact (withDensity_eq_iff_of_sigmaFinite hp.aemeasurable (hr.comp hg).aemeasurable).1 h

/-- Disintegrate over the law of the exterior itself. -/
theorem HasExteriorDLR.eq_bind_exterior {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) (W : BoundedRegion) :
    (P : Measure Configuration) = ((P : Measure Configuration).map W.exterior).bind
      (Γ.exteriorKernel W) := by
  have hm : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  rw [Measure.bind_map hm.aemeasurable (Γ.exteriorKernel W).aemeasurable]
  ext A hA
  rw [Measure.bind_apply hA (by fun_prop)]
  have h := hDLR W A univ hA MeasurableSet.univ
  rw [Measure.restrict_univ, inter_univ] at h
  refine h.symm.trans (lintegral_congr fun γ => ?_)
  exact Kernel.comap_apply' (Γ.exteriorKernel W) hm γ A

theorem HasExteriorDLR.isFixedKernelGibbs {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) : IsFixedKernelGibbs Γ P := by
  intro W
  ext A hA
  rw [Measure.bind_apply hA (Γ.window W).aemeasurable]
  simpa only [Measure.restrict_univ, inter_univ] using hDLR W A univ hA MeasurableSet.univ

/-- Global absolute continuity and the conditional likelihood formula from equation (11). -/
theorem HasExteriorDLR.llr_map_eq_conditional {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) (W : BoundedRegion)
    {T : Configuration → Configuration} (hT : Measurable T)
    (hFix : ∀ γ, W.exterior (T γ) = W.exterior γ)
    (hAc : ∀ᵐ η ∂((P : Measure Configuration).map W.exterior),
      ((Γ.exteriorKernel W).map T) η ≪ Γ.exteriorKernel W η) :
    (P : Measure Configuration).map T ≪ (P : Measure Configuration) ∧
      ∀ᵐ η ∂((P : Measure Configuration).map W.exterior),
        ∀ᵐ γ ∂Γ.exteriorKernel W η,
          llr ((P : Measure Configuration).map T) P (T γ) =
            Real.log ((Kernel.rnDeriv ((Γ.exteriorKernel W).map T)
              (Γ.exteriorKernel W) η (T γ)).toReal) := by
  let μ := (P : Measure Configuration)
  let π := μ.map W.exterior
  let κ := Γ.exteriorKernel W
  have hκ : IsMarkovKernel κ := (Γ.isExteriorGibbsKernel W).1
  have hm : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  have hDis : μ = π.bind κ := hDLR.eq_bind_exterior W
  have hInside : ∀ᵐ η ∂π, η ∈ Configuration.Inside W.carrierᶜ :=
    (ae_map_iff hm.aemeasurable (Configuration.measurableSet_inside W.measurable.compl)).2
      (ae_of_all _ fun γ => Configuration.restrict_inside γ W.measurable.compl)
  have hSupport : ∀ᵐ η ∂π, ∀ᵐ γ ∂κ η, W.exterior γ = η := by
    exact hInside.mono fun _ hη => Γ.ae_exteriorKernel_exterior W _ hη
  have hAcGlobal : μ.map T ≪ μ := by
    rw [hDis]
    exact map_bind_absolutelyContinuous hm hT hSupport hAc
  have hRN : kernelTransportDensity κ (κ.map T) W.exterior =ᵐ[μ] (μ.map T).rnDeriv μ := by
    have hRN' := kernelTransportDensity_ae_eq_rnDeriv hm hSupport hAc
    rwa [← Measure.map_comp π κ hT, ← hDis] at hRN'
  refine ⟨hAcGlobal, ?_⟩
  have hRNmap := hAcGlobal.ae_le hRN
  have hAlong : ∀ᵐ γ ∂μ,
      kernelTransportDensity κ (κ.map T) W.exterior (T γ) = (μ.map T).rnDeriv μ (T γ) :=
    (ae_map_iff hT.aemeasurable (measurableSet_eq_fun
      (measurable_kernelTransportDensity κ (κ.map T) hm) (Measure.measurable_rnDeriv _ _))).1 hRNmap
  have hAlong' : ∀ᵐ γ ∂π.bind κ,
      kernelTransportDensity κ (κ.map T) W.exterior (T γ) = (μ.map T).rnDeriv μ (T γ) := by
    rwa [← hDis]
  have hAlongFiber := Measure.ae_ae_of_ae_comp (κ := κ) (μ := π) hAlong'
  filter_upwards [hAlongFiber, hSupport] with η hη hηSupport
  filter_upwards [hη, hηSupport] with γ hγ hγSupport
  unfold llr
  rw [← hγ, kernelTransportDensity, hFix, hγSupport]

end SineBetaTailTriviality

end
