module

public import SineBetaMom.HyperbolicReflectedUpwardAssembly
public import SineBetaMom.HyperbolicReflectedRotationHorizontalIntegral
public import SineBetaMom.HyperbolicEndpointSourceFullLaw
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

/-- The exact stopped upward law and independent Pearson boundary on every
positive horizon, using the constructed source horizontal driver. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_pos
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {δ : ℝ} (hδ : -1/2 < δ) {T : ℝ≥0} (hT : 0 < T) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockStoppedGeometry δ T p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let P := hyperbolicEndpointSourceModel μB μW
  have hP : IsBrownianNoise P := isBrownianNoise_hyperbolicEndpointSourceModel hB hW
  have h0 (p : P.Sample) : P.noise 0 p = (0,0) := hyperbolicEndpointSourceModel_noise_zero μB μW p
  obtain ⟨H,X,hH,hX0,hX,hEq,hLeft,hClock⟩ := exists_hyperbolicEndpointSourceHorizontal hB hW δ
  have hCont : ∀ᵐ p ∂P.law, ContinuousOn (fun t => X t p) (Icc 0 (T:ℝ)) := by
    filter_upwards [hEq] with p hp
    have h : (fun t => X t p) = extendOneSidedPath (H p) := funext hp
    rw [h]
    exact (continuous_extendOneSidedPath (H p)).continuousOn
  apply map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_source hB hW hδ hH hClock hEq T
  apply Eventually.of_forall
  intro q
  obtain ⟨I,hI,hWM,hWeighted⟩ := exists_hyperbolicReflectedSourceHorizontalDriver hP h0
    (NNReal.coe_pos.mpr hT) hX hCont q δ hLeft
  exact (hasLaw_hyperbolicReflectedUpwardStopped_of_prefix hB hW q δ (by linarith) T
    (Eventually.of_forall hX0) hEq hX hLeft hI hWM hWeighted).map_eq

private theorem hyperbolicEndpointGeometryStop_clockStopped_le {S T : ℝ≥0} (hST : S ≤ T) (δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointGeometryStop S (hyperbolicEndpointClockStoppedGeometry δ T p) =
      hyperbolicEndpointClockStoppedGeometry δ S p := by
  ext1 u
  simp only [hyperbolicEndpointGeometryStop_apply,hyperbolicEndpointClockStoppedGeometry,
    hyperbolicEndpointStoppedGeometry_apply,min_assoc,min_eq_left hST]

/-- The exact cutoff law, including time zero, follows by observing the
shorter horizon inside a strictly positive larger one. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_brownian
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {δ : ℝ} (hδ : -1/2 < δ) (S : ℝ≥0) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockStoppedGeometry δ S p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) S)) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let T := S+1
  have hST : S ≤ T := by simp [T]
  have hTp : 0 < T := by unfold T; positivity
  let Q (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  let G (t : ℝ≥0) (p : OneSidedRealPath × OneSidedRealPath) :=
    (Q p, hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockStoppedGeometry δ t p))
  let U (t : ℝ≥0) := hyperbolicEndpointClockStoppedGeometry (-δ-1) t
  let stop := hyperbolicEndpointGeometryStop S
  let stopPair := Prod.map (id : ℝ → ℝ) stop
  have hQ : Measurable Q := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hG : Measurable (G T) := hQ.prodMk (measurable_hyperbolicEndpointReflectedGeometry.comp
    (hQ.prodMk (measurable_hyperbolicEndpointClockStoppedGeometry δ T)))
  have hU : Measurable (U T) := measurable_hyperbolicEndpointClockStoppedGeometry (-δ-1) T
  have hStop : Measurable stop := measurable_hyperbolicEndpointGeometryStop S
  have hStopPair : Measurable stopPair := measurable_id.prodMap hStop
  have hUp := map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_pos hB hW hδ hTp
  change (μB.prod μW).map (G T) = (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (U T)) at hUp
  have hM := congrArg (Measure.map stopPair) hUp
  rw [Measure.map_map hStopPair hG] at hM
  change (μB.prod μW).map (stopPair ∘ G T) =
    ((cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (U T))).map (Prod.map id stop) at hM
  rw [← Measure.map_prod_map _ _ measurable_id hStop,Measure.map_id,Measure.map_map hStop hU] at hM
  have hUeq : stop ∘ U T = U S :=
    funext (hyperbolicEndpointGeometryStop_clockStopped_le hST (-δ-1))
  have hGeq : stopPair ∘ G T = G S := by
    funext p
    refine Prod.ext rfl ?_
    change stop (hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockStoppedGeometry δ T p)) =
      hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockStoppedGeometry δ S p)
    calc
      _ = hyperbolicEndpointReflectedGeometry (Q p)
          (hyperbolicEndpointGeometryStop S (hyperbolicEndpointClockStoppedGeometry δ T p)) :=
        (hyperbolicEndpointReflectedGeometry_stop (Q p) S
          (G := hyperbolicEndpointClockStoppedGeometry δ T p) (fun u =>
            hyperbolicEndpointStoppedGeometry_height_pos δ T _ u)).symm
      _ = _ := by rw [hyperbolicEndpointGeometryStop_clockStopped_le hST δ p]
  rw [hGeq,hUeq] at hM
  exact hM

/-- Full upward clock geometry and the literal Pearson endpoint factor
under the reflection, on arbitrary independent Brownian path laws. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_eq_prod
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {δ : ℝ} (hδ : -1/2 < δ) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockGeometry δ p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockGeometry (-δ-1))) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  exact map_hyperbolicEndpointClockEndpoint_reflected_eq_prod_of_stopped hδ
    (map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_brownian hB hW hδ)

end SineBetaMom

end
