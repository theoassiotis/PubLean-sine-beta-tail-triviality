module

public import SineBetaMom.HyperbolicEndpointSourceEndpoint
public import SineBetaMom.HyperbolicEndpointDoobLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace SineBetaMom

/-- The endpoint Doob weight evaluated at the cutoff of the stopped
position-height path, normalized at the unit-height initial state. -/
noncomputable def hyperbolicEndpointGeometryDensity (δ : ℝ) (T : ℝ≥0) (q : ℝ)
    (G : HyperbolicEndpointGeometryPath) : ℝ≥0∞ :=
  ENNReal.ofReal (hyperbolicEndpointWeight q δ (G T).1 (G T).2 /
    hyperbolicEndpointWeight q δ 0 1)

theorem measurable_hyperbolicEndpointGeometryDensity (δ : ℝ) (T : ℝ≥0) (q : ℝ) :
    Measurable (hyperbolicEndpointGeometryDensity δ T q) := by
  let F (z : ℝ × ℝ) := hyperbolicEndpointWeight q δ z.1 z.2 / hyperbolicEndpointWeight q δ 0 1
  have hF : Measurable F := by
    unfold F hyperbolicEndpointWeight hyperbolicEndpointRadiusSq
    fun_prop
  exact (hF.comp (ContinuousMap.measurable_eval T)).ennreal_ofReal

private theorem map_withDensity_geometry_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} {g : B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext S hS
  rw [Measure.map_apply hf hS, withDensity_apply _ (hS.preimage hf), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage hf), ← lintegral_indicator hS,
    lintegral_map (hg.indicator hS) hf]
  apply lintegral_congr
  intro a
  by_cases ha : f a ∈ S <;> simp [ha,Function.comp_def]

/-- The stopped geometries have the same unconditioned law on the weighted
and variance-clock constructions. -/
theorem map_hyperbolicEndpointSourceStoppedGeometry_eq_clock {μB μW : Measure OneSidedRealPath}
    (δ : ℝ) (T : ℝ≥0) {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) :
    (hyperbolicEndpointSourceModel μB μW).law.map (hyperbolicEndpointSourceStoppedGeometry δ T H) =
      (hyperbolicEndpointDoobPastLaw μB μW δ T).map (hyperbolicEndpointClockStoppedGeometry δ T) := by
  let F := hyperbolicEndpointStoppedGeometry δ T
  have hF : Measurable F := measurable_hyperbolicEndpointStoppedGeometry δ T
  have hClock := measurable_fst.prodMk (measurable_hyperbolicHorizontalClockPath δ)
  have h := congrArg (Measure.map F) hLaw
  rw [Measure.map_map hF (measurable_hyperbolicEndpointSourcePositivePair.fst.prodMk hH),
    Measure.map_map hF hClock] at h
  rw [hyperbolicEndpointDoobPastLaw,Measure.map_map (measurable_hyperbolicEndpointClockStoppedGeometry δ T)
    (measurable_hyperbolicEndpointPast (δ+1/2) T)]
  refine h.trans (Measure.map_congr (Eventually.of_forall fun p => ?_))
  exact (hyperbolicEndpointClockStoppedGeometry_of_past δ T p).symm

/-- The clock-source endpoint kernel transported onto stopped geometry. -/
noncomputable def hyperbolicEndpointConditionedGeometryKernel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) (δ : ℝ) (T : ℝ≥0) :
    Kernel ℝ HyperbolicEndpointGeometryPath :=
  (hyperbolicEndpointDoobKernel hB hW δ T).map (hyperbolicEndpointClockStoppedGeometry δ T)

theorem isMarkovKernel_hyperbolicEndpointConditionedGeometryKernel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ) (T : ℝ≥0) :
    IsMarkovKernel (hyperbolicEndpointConditionedGeometryKernel hB hW δ T) := by
  let : IsMarkovKernel (hyperbolicEndpointDoobKernel hB hW δ T) :=
    isMarkovKernel_hyperbolicEndpointDoobKernel hB hW hδ T
  unfold hyperbolicEndpointConditionedGeometryKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_hyperbolicEndpointClockStoppedGeometry δ T)

/-- The original source's joint endpoint and stopped geometry law is
exactly disintegrated by the transported clock-source kernel. -/
theorem map_hyperbolicEndpointSourceEndpoint_stopped_eq_compProd {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) (T : ℝ≥0) :
    (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => (hyperbolicPhysicalHorizontalEndpoint (H p),hyperbolicEndpointSourceStoppedGeometry δ T H p)) =
      (cjPearsonLaw (δ+1)) ⊗ₘ hyperbolicEndpointConditionedGeometryKernel hB hW δ T := by
  let K := hyperbolicEndpointDoobKernel hB hW δ T
  let : IsMarkovKernel K := isMarkovKernel_hyperbolicEndpointDoobKernel hB hW hδ T
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let S := hyperbolicEndpointClockStoppedGeometry δ T
  let E (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  let R := hyperbolicEndpointPast (δ+1/2) T
  have hS : Measurable S := measurable_hyperbolicEndpointClockStoppedGeometry δ T
  have hE : Measurable E := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hR : Measurable R := measurable_hyperbolicEndpointPast (δ+1/2) T
  rw [map_hyperbolicEndpointSourceEndpoint_stopped_eq_clock hB hW hδ hH hLaw T]
  change (μB.prod μW).map (fun p => (E p,S p)) = cjPearsonLaw (δ+1) ⊗ₘ K.map S
  rw [Measure.compProd_map hS, ← map_hyperbolicBrownianEndpoint_past_eq_compProd_DoobKernel hB hW 1 hδ T,
    Measure.map_map (measurable_id.prodMap hS) (hE.prodMk hR)]
  exact Measure.map_congr (Eventually.of_forall fun p =>
    Prod.ext rfl (hyperbolicEndpointClockStoppedGeometry_of_past δ T p).symm)

/-- At every real endpoint, the transported conditional version has
exactly the normalized Doob density relative to the unconditioned geometry. -/
theorem hyperbolicEndpointConditionedGeometryKernel_apply {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) (T : ℝ≥0) (q : ℝ) :
    hyperbolicEndpointConditionedGeometryKernel hB hW δ T q =
      ((hyperbolicEndpointSourceModel μB μW).law.map (hyperbolicEndpointSourceStoppedGeometry δ T H)).withDensity
        (hyperbolicEndpointGeometryDensity δ T q) := by
  let S := hyperbolicEndpointClockStoppedGeometry δ T
  have hS : Measurable S := measurable_hyperbolicEndpointClockStoppedGeometry δ T
  let L := hyperbolicEndpointGeometryDensity δ T q
  have hL : Measurable L := measurable_hyperbolicEndpointGeometryDensity δ T q
  have hRatio : hyperbolicEndpointDoobRatio δ T q = L ∘ S := by
    funext d
    rw [hyperbolicEndpointDoobRatio_eq_weight hδ]
    unfold L hyperbolicEndpointGeometryDensity
    rw [Function.comp_apply]
    have h := hyperbolicEndpointClockStoppedGeometry_at_cutoff δ T d
    change S d T = _ at h
    rw [h]
  unfold hyperbolicEndpointConditionedGeometryKernel
  rw [Kernel.map_apply _ hS,hyperbolicEndpointDoobKernel_apply,hRatio,
    map_withDensity_geometry_comp _ hS hL,map_hyperbolicEndpointSourceStoppedGeometry_eq_clock δ T hH hLaw]

/-- The tilted original source with its actual adapted position gives the
same stopped geometry as the normalized endpoint kernel version. -/
theorem map_hyperbolicEndpointSourceGeometry_withDensity {μB μW : Measure OneSidedRealPath}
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
    (P.law.withDensity (fun p => ENNReal.ofReal
      (hyperbolicEndpointWeight q δ (X (T:ℝ) p) (hyperbolicStepHeight P (δ+1/2) (T:ℝ) p) /
        hyperbolicEndpointWeight q δ 0 1))).map (hyperbolicEndpointSourceStoppedGeometry δ T H) =
      hyperbolicEndpointConditionedGeometryKernel hB hW δ T q := by
  let G := hyperbolicEndpointSourceStoppedGeometry δ T H
  let L := hyperbolicEndpointGeometryDensity δ T q
  have hG : Measurable G := measurable_hyperbolicEndpointSourceStoppedGeometry δ T hH
  have hL : Measurable L := measurable_hyperbolicEndpointGeometryDensity δ T q
  dsimp only
  have hA := ae_hyperbolicEndpointSourceStoppedGeometry_at_cutoff δ T hEq
  have hF : (fun p => ENNReal.ofReal
      (hyperbolicEndpointWeight q δ (X (T:ℝ) p)
        (hyperbolicStepHeight (hyperbolicEndpointSourceModel μB μW) (δ+1/2) (T:ℝ) p) /
          hyperbolicEndpointWeight q δ 0 1)) =ᵐ[(hyperbolicEndpointSourceModel μB μW).law] L ∘ G := by
    filter_upwards [hA] with p hp
    change G p T = _ at hp
    unfold L hyperbolicEndpointGeometryDensity
    rw [Function.comp_apply,hp]
  rw [withDensity_congr_ae hF,map_withDensity_geometry_comp _ hG hL]
  exact (hyperbolicEndpointConditionedGeometryKernel_apply hB hW hδ hH hLaw T q).symm

end SineBetaMom

end
