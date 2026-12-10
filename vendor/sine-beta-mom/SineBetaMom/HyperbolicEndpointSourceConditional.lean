module

public import SineBetaMom.HyperbolicEndpointSourceDoob
public import SineBetaMom.HyperbolicEndpointSourceConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory

namespace SineBetaMom

theorem standardBorel_hyperbolicEndpointGeometryPath : StandardBorelSpace HyperbolicEndpointGeometryPath := by
  let : PolishSpace HyperbolicEndpointGeometryPath := {
    toSecondCountableTopology := inferInstance,
    toIsCompletelyMetrizableSpace := inferInstance }
  infer_instance

/-- For marginal-almost every endpoint the regular conditional law of the
original stopped position-height path is the normalized Doob density. -/
theorem ae_condDistrib_hyperbolicEndpointSourceGeometry_eq_withDensity {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) (T : ℝ≥0) :
    let _ : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
    let _ : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
    let _ : StandardBorelSpace HyperbolicEndpointGeometryPath := standardBorel_hyperbolicEndpointGeometryPath
    let P := hyperbolicEndpointSourceModel μB μW
    let G := hyperbolicEndpointSourceStoppedGeometry δ T H
    ∀ᵐ q ∂cjPearsonLaw (δ+1),
      condDistrib G (fun p => hyperbolicPhysicalHorizontalEndpoint (H p)) P.law q =
        (P.law.map G).withDensity (hyperbolicEndpointGeometryDensity δ T q) := by
  dsimp only
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : StandardBorelSpace HyperbolicEndpointGeometryPath := standardBorel_hyperbolicEndpointGeometryPath
  let P := hyperbolicEndpointSourceModel μB μW
  let Q (p : HyperbolicEndpointSourceSample) := hyperbolicPhysicalHorizontalEndpoint (H p)
  let G := hyperbolicEndpointSourceStoppedGeometry δ T H
  let K := hyperbolicEndpointConditionedGeometryKernel hB hW δ T
  let : IsMarkovKernel K := isMarkovKernel_hyperbolicEndpointConditionedGeometryKernel hB hW hδ T
  have hQ : Measurable Q := measurable_hyperbolicPhysicalHorizontalEndpoint.comp hH
  have hG : Measurable G := measurable_hyperbolicEndpointSourceStoppedGeometry δ T hH
  have hMap : P.law.map Q = cjPearsonLaw (δ+1) :=
    (hasLaw_hyperbolicEndpointSourceEndpoint hB hW hδ hH hLaw).map_eq
  have hJoint : P.law.map (fun p => (Q p,G p)) = (P.law.map Q) ⊗ₘ K := by
    rw [hMap]
    exact map_hyperbolicEndpointSourceEndpoint_stopped_eq_compProd hB hW hδ hH hLaw T
  have hAE := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hQ hG hJoint
  rw [hMap] at hAE
  filter_upwards [hAE] with q hq
  exact hq.trans (hyperbolicEndpointConditionedGeometryKernel_apply hB hW hδ hH hLaw T q)

/-- The likelihood on the original Brownian source has mass one at every
real endpoint, as witnessed by its pushforward to the conditioned geometry. -/
theorem lintegral_hyperbolicEndpointSourceGeometryLikelihood_eq_one {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)))
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) (T : ℝ≥0) (q : ℝ) :
    let P := hyperbolicEndpointSourceModel μB μW
    (∫⁻ p, ENNReal.ofReal
      (hyperbolicEndpointWeight q δ (X (T:ℝ) p) (hyperbolicStepHeight P (δ+1/2) (T:ℝ) p) /
        hyperbolicEndpointWeight q δ 0 1) ∂P.law) = 1 := by
  let P := hyperbolicEndpointSourceModel μB μW
  let L (p : HyperbolicEndpointSourceSample) := ENNReal.ofReal
    (hyperbolicEndpointWeight q δ (X (T:ℝ) p) (hyperbolicStepHeight P (δ+1/2) (T:ℝ) p) /
      hyperbolicEndpointWeight q δ 0 1)
  let G := hyperbolicEndpointSourceStoppedGeometry δ T H
  let K := hyperbolicEndpointConditionedGeometryKernel hB hW δ T
  let : IsMarkovKernel K := isMarkovKernel_hyperbolicEndpointConditionedGeometryKernel hB hW hδ T
  have hG : Measurable G := measurable_hyperbolicEndpointSourceStoppedGeometry δ T hH
  have hMap : (P.law.withDensity L).map G = K q :=
    map_hyperbolicEndpointSourceGeometry_withDensity hB hW hδ hH hLaw hEq T q
  have hMass : ((P.law.withDensity L).map G) Set.univ = 1 := hMap ▸ measure_univ
  rw [Measure.map_apply hG MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hMass
  exact hMass

end SineBetaMom

end
