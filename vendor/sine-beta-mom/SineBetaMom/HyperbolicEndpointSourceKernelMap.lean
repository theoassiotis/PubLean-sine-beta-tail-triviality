module

public import SineBetaMom.HyperbolicEndpointSourceReflection

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace SineBetaMom

/-- Mapping each conditional kernel with a measurable parameter-dependent
observation produces a product law when its image law is constant almost everywhere. -/
theorem map_compProd_varying_eq_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {K : Kernel A B} [IsMarkovKernel K] {f : A → B → C} (hf : Measurable (Function.uncurry f))
    (h : ∀ᵐ a ∂μ, (K a).map (f a) = ν) :
    (μ ⊗ₘ K).map (fun p => (p.1,f p.1 p.2)) = μ.prod ν := by
  let F (p : A × B) := (p.1,f p.1 p.2)
  have hF : Measurable F := measurable_fst.prodMk hf
  change (μ ⊗ₘ K).map F = μ.prod ν
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hF (hU.prod hV), Measure.compProd_apply (hF (hU.prod hV)), Measure.prod_prod]
  have hMass : (∫⁻ a, U.indicator (fun _ => ν V) a ∂μ) = μ U * ν V := by
    rw [lintegral_indicator hU, lintegral_const]
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,mul_comm]
  rw [← hMass]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  by_cases hIn : a ∈ U
  · have hPre : Prod.mk a ⁻¹' (F ⁻¹' (U ×ˢ V)) = f a ⁻¹' V := by
      ext b
      simp [F,hIn]
    have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
    rw [hPre,indicator_of_mem hIn, ← Measure.map_apply hfa hV, ha]
  · have hPre : Prod.mk a ⁻¹' (F ⁻¹' (U ×ˢ V)) = ∅ := by
      ext b
      simp [F,hIn]
    rw [hPre,measure_empty,indicator_of_notMem hIn]

/-- The exact stopped clock-source disintegration underlying the reflected
path and endpoint law. -/
theorem map_hyperbolicEndpointClockEndpoint_stopped_eq_compProd {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    (T : ℝ≥0) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointClockStoppedGeometry δ T p)) =
      cjPearsonLaw (δ+1) ⊗ₘ hyperbolicEndpointConditionedGeometryKernel hB hW δ T := by
  obtain ⟨H,_,hH,_,_,_,_,hClock⟩ := exists_hyperbolicEndpointSourceHorizontal hB hW δ
  exact (map_hyperbolicEndpointSourceEndpoint_stopped_eq_clock hB hW hδ hH hClock T).symm.trans
    (map_hyperbolicEndpointSourceEndpoint_stopped_eq_compProd hB hW hδ hH hClock T)

/-- A common reflected law under each stopped conditional geometry gives
the joint product of the original endpoint and the upward clock geometry. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    (T : ℝ≥0)
    (hUpward : ∀ᵐ q ∂cjPearsonLaw (δ+1),
      (hyperbolicEndpointConditionedGeometryKernel hB hW δ T q).map (hyperbolicEndpointReflectedGeometry q) =
        (μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockStoppedGeometry δ T p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let K := hyperbolicEndpointConditionedGeometryKernel hB hW δ T
  let : IsMarkovKernel K := isMarkovKernel_hyperbolicEndpointConditionedGeometryKernel hB hW hδ T
  let R (p : ℝ × HyperbolicEndpointGeometryPath) := (p.1,hyperbolicEndpointReflectedGeometry p.1 p.2)
  let U (p : OneSidedRealPath × OneSidedRealPath) := ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointClockStoppedGeometry δ T p)
  have hR : Measurable R := measurable_fst.prodMk measurable_hyperbolicEndpointReflectedGeometry
  have hU : Measurable U := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2.prodMk
    (measurable_hyperbolicEndpointClockStoppedGeometry δ T)
  change (μB.prod μW).map (R ∘ U) = _
  rw [← Measure.map_map hR hU,map_hyperbolicEndpointClockEndpoint_stopped_eq_compProd hB hW hδ T]
  exact map_compProd_varying_eq_prod (K := K) measurable_hyperbolicEndpointReflectedGeometry hUpward

end SineBetaMom

end
