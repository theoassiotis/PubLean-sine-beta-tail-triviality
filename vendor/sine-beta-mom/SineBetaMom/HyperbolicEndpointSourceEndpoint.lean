module

public import SineBetaMom.HyperbolicEndpointSourceGeometry
public import SineBetaMom.ReversedHyperbolicPastClockEndpoint
public import SineBetaMom.HyperbolicClockLaplace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- The endpoint and the whole stopped geometry on the original weighted
source have the same joint law as in the independent clock construction. -/
theorem map_hyperbolicEndpointSourceEndpoint_stopped_eq_clock {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) (T : ℝ≥0) :
    (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => (hyperbolicPhysicalHorizontalEndpoint (H p),hyperbolicEndpointSourceStoppedGeometry δ T H p)) =
      (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
        hyperbolicEndpointClockStoppedGeometry δ T p)) := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let J (w : OneSidedRealPath × OneSidedRealPath) :=
    (hyperbolicPhysicalHorizontalEndpoint w.2,hyperbolicEndpointStoppedGeometry δ T w)
  have hJ : Measurable J := (measurable_hyperbolicPhysicalHorizontalEndpoint.comp measurable_snd).prodMk
    (measurable_hyperbolicEndpointStoppedGeometry δ T)
  have hOriginal := measurable_hyperbolicEndpointSourcePositivePair.fst.prodMk hH
  have hClock : Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)) :=
    measurable_fst.prodMk (measurable_hyperbolicHorizontalClockPath δ)
  have h := congrArg (Measure.map J) hLaw
  rw [Measure.map_map hJ hOriginal,Measure.map_map hJ hClock] at h
  refine h.trans (Measure.map_congr ?_)
  filter_upwards [ae_tendsto_hyperbolicHorizontalClockPath_atTop hB (μW := μW) hδ] with p hp
  exact Prod.ext (hyperbolicPhysicalHorizontalEndpoint_eq_of_tendsto hp) rfl

/-- The endpoint observed from the original horizontal path has the exact
Pearson law. -/
theorem hasLaw_hyperbolicEndpointSourceEndpoint {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) :
    HasLaw (fun p => hyperbolicPhysicalHorizontalEndpoint (H p)) (cjPearsonLaw (δ+1))
      (hyperbolicEndpointSourceModel μB μW).law := by
  have hQ : Measurable (fun p => hyperbolicPhysicalHorizontalEndpoint (H p)) :=
    measurable_hyperbolicPhysicalHorizontalEndpoint.comp hH
  have hE := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hS := measurable_hyperbolicEndpointSourceStoppedGeometry δ 0 hH
  have hC := measurable_hyperbolicEndpointClockStoppedGeometry δ 0
  have h := congrArg (Measure.map (Prod.fst : ℝ × HyperbolicEndpointGeometryPath → ℝ))
    (map_hyperbolicEndpointSourceEndpoint_stopped_eq_clock hB hW hδ hH hLaw 0)
  rw [Measure.map_map measurable_fst (hQ.prodMk hS),Measure.map_map measurable_fst (hE.prodMk hC)] at h
  exact ⟨hQ.aemeasurable,h.trans (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW 1 hδ).map_eq⟩

end SineBetaMom

end
