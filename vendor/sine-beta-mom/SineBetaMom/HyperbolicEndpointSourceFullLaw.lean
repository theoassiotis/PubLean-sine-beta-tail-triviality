module

public import SineBetaMom.HyperbolicEndpointSourceKernelMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace SineBetaMom

/-- Stopping at integer times tends to the entire path in the compact-open
 topology, since the observations eventually agree on each compact set. -/
theorem tendsto_hyperbolicEndpointGeometryStop_atTop (G : HyperbolicEndpointGeometryPath) :
    Tendsto (fun n : ℕ => hyperbolicEndpointGeometryStop (n:ℝ≥0) G) atTop (𝓝 G) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U _ hG
  obtain ⟨a,ha⟩ := hK.bddAbove
  obtain ⟨N,hN⟩ := exists_nat_ge a
  filter_upwards [eventually_ge_atTop N] with n hn u hu
  rw [hyperbolicEndpointGeometryStop_apply,min_eq_left ((ha hu).trans (hN.trans (Nat.cast_le.mpr hn)))]
  exact hG hu

/-- Laws of an endpoint and an entire geometry agree if all their stopped
joint laws agree. -/
theorem measure_eq_of_joint_hyperbolicEndpointGeometryStop_eq {μ ν : Measure (ℝ × HyperbolicEndpointGeometryPath)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ T : ℝ≥0, μ.map (Prod.map id (hyperbolicEndpointGeometryStop T)) =
      ν.map (Prod.map id (hyperbolicEndpointGeometryStop T))) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F (n : ℕ) := Prod.map (id : ℝ → ℝ) (hyperbolicEndpointGeometryStop (n:ℝ≥0))
  have hF (n : ℕ) : Measurable (F n) := measurable_id.prodMap (measurable_hyperbolicEndpointGeometryStop n)
  have hCon (p : ℝ × HyperbolicEndpointGeometryPath) : Tendsto (fun n => F n p) atTop (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_hyperbolicEndpointGeometryStop_atTop p.2)
  have hLim (m : Measure (ℝ × HyperbolicEndpointGeometryPath)) [IsFiniteMeasure m] :
      Tendsto (fun n => ∫ p, f (F n p) ∂m) atTop (𝓝 (∫ p, f p ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (hF n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun p => f.norm_coe_le_norm (F n p)
    · exact Eventually.of_forall fun p => (f.continuous.tendsto p).comp (hCon p)
  have he (n : ℕ) : (∫ p, f (F n p) ∂μ) = ∫ p, f (F n p) ∂ν := by
    have hEq : μ.map (F n) = ν.map (F n) := h n
    rw [← integral_map (hF n).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      ← integral_map (μ := ν) (hF n).aemeasurable f.continuous.measurable.aestronglyMeasurable, hEq]
  exact tendsto_nhds_unique (hLim μ) ((hLim ν).congr' (Eventually.of_forall fun n => (he n).symm))

/-- Promote the reflected upward factorization from all deterministic
cutoffs to the full compact-open path, with exactly the real Pearson endpoint. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_eq_prod_of_stopped {μB μW : Measure OneSidedRealPath}
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μW] {δ : ℝ} (hδ : -1/2 < δ)
    (hStopped : ∀ T : ℝ≥0,
      (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
        hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
          (hyperbolicEndpointClockStoppedGeometry δ T p))) =
        (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T))) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockGeometry δ p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockGeometry (-δ-1))) := by
  let ρ := cjPearsonLaw (δ+1)
  let : IsProbabilityMeasure ρ := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let U := hyperbolicEndpointClockGeometry (-δ-1)
  let Q (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  let J (p : OneSidedRealPath × OneSidedRealPath) :=
    (Q p,hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockGeometry δ p))
  have hQ : Measurable Q := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hJ : Measurable J := hQ.prodMk (measurable_hyperbolicEndpointReflectedGeometry.comp
    (hQ.prodMk (measurable_hyperbolicEndpointClockGeometry δ)))
  have hU : Measurable U := measurable_hyperbolicEndpointClockGeometry (-δ-1)
  change (μB.prod μW).map J = ρ.prod ((μB.prod μW).map U)
  apply measure_eq_of_joint_hyperbolicEndpointGeometryStop_eq
  intro T
  let stop := hyperbolicEndpointGeometryStop T
  have hStop : Measurable stop := measurable_hyperbolicEndpointGeometryStop T
  change ((μB.prod μW).map J).map (Prod.map id stop) = (ρ.prod ((μB.prod μW).map U)).map (Prod.map id stop)
  rw [Measure.map_map (measurable_id.prodMap hStop) hJ,
    ← Measure.map_prod_map ρ ((μB.prod μW).map U) measurable_id hStop,Measure.map_id,
    Measure.map_map hStop hU]
  have hJStop : Prod.map (id : ℝ → ℝ) stop ∘ J = (fun p =>
      (Q p,hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockStoppedGeometry δ T p))) := by
    funext p
    change (Q p,stop (hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockGeometry δ p))) = _
    refine Prod.ext (by rfl) ?_
    change hyperbolicEndpointGeometryStop T (hyperbolicEndpointReflectedGeometry (Q p)
      (hyperbolicEndpointClockGeometry δ p)) =
      hyperbolicEndpointReflectedGeometry (Q p) (hyperbolicEndpointClockStoppedGeometry δ T p)
    rw [← hyperbolicEndpointReflectedGeometry_stop (Q p) T (hyperbolicEndpointClockGeometry_height_pos δ p),
      hyperbolicEndpointGeometryStop_clock]
  have hUStop : stop ∘ U = hyperbolicEndpointClockStoppedGeometry (-δ-1) T :=
    funext (hyperbolicEndpointGeometryStop_clock (-δ-1) T)
  rw [hJStop,hUStop]
  exact hStopped T

end SineBetaMom

end
