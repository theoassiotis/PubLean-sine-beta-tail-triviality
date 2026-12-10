module

public import SineBetaMom.HyperbolicEndpointSourceKernelMap

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SineBetaMom

/-- Reflecting the stopped source path gives the literal reflected adapted
geometry at every time on a full event under any source likelihood. -/
theorem ae_hyperbolicEndpointReflectedSourceStoppedGeometry_apply {μB μW : Measure OneSidedRealPath}
    (δ q : ℝ) (T : ℝ≥0) {H : HyperbolicEndpointSourceSample → OneSidedRealPath}
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) (L : HyperbolicEndpointSourceSample → ℝ≥0∞) :
    let P := hyperbolicEndpointSourceModel μB μW
    ∀ᵐ p ∂P.law.withDensity L, ∀ u : ℝ≥0,
      let t := ((min u T : ℝ≥0):ℝ)
      let y := hyperbolicStepHeight P (δ+1/2) t p
      hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointSourceStoppedGeometry δ T H p) u =
        (hyperbolicReflectedRotationX q (X t p) y,hyperbolicReflectedRotationY q (X t p) y) := by
  let P := hyperbolicEndpointSourceModel μB μW
  have hAC : P.law.withDensity L ≪ P.law := withDensity_absolutelyContinuous P.law L
  filter_upwards [hAC.ae_le hEq] with p hp u
  let G := hyperbolicEndpointSourceStoppedGeometry δ T H p
  have hYpos (v : ℝ≥0) : 0 < (G v).2 := hyperbolicEndpointStoppedGeometry_height_pos δ T _ v
  rw [hyperbolicEndpointReflectedGeometry_apply q hYpos u]
  let t := min u T
  have hX : (G u).1 = X (t:ℝ) p := by
    rw [hp (t:ℝ), Real.toNNReal_coe]
    rfl
  have hY : (G u).2 = hyperbolicStepHeight P (δ+1/2) (t:ℝ) p := by
    have hN := congrArg Prod.snd (hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p t.coe_nonneg)
    change hyperbolicHeight (δ+1/2) (extendOneSidedPath (hyperbolicEndpointSourcePositivePair p).1) (t:ℝ) = _
    unfold hyperbolicHeight extendOneSidedPath hyperbolicStepHeight
    rw [hN]
  rw [hX,hY]

/-- A checked reflected-path law on the tilted original source passes to
the exact stopped endpoint and reflected-clock product law. -/
theorem map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_source {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hClock : (hyperbolicEndpointSourceModel μB μW).law.map (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)))
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law, ∀ t : ℝ, X t p = H p t.toNNReal) (T : ℝ≥0)
    (hUp : let P := hyperbolicEndpointSourceModel μB μW
      ∀ᵐ q ∂cjPearsonLaw (δ+1),
        (P.law.withDensity (fun p => ENNReal.ofReal
          (hyperbolicEndpointWeight q δ (X (T:ℝ) p) (hyperbolicStepHeight P (δ+1/2) (T:ℝ) p) /
            hyperbolicEndpointWeight q δ 0 1))).map
          (fun p => hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointSourceStoppedGeometry δ T H p)) =
          (μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) :
    (μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockStoppedGeometry δ T p))) =
      (cjPearsonLaw (δ+1)).prod ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) := by
  apply map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod hB hW hδ T
  filter_upwards [hUp] with q hq
  let G := hyperbolicEndpointSourceStoppedGeometry δ T H
  have hG : Measurable G := measurable_hyperbolicEndpointSourceStoppedGeometry δ T hH
  have hRot : Measurable (hyperbolicEndpointReflectedGeometry q) :=
    measurable_hyperbolicEndpointReflectedGeometry.comp measurable_prodMk_left
  rw [← map_hyperbolicEndpointSourceGeometry_withDensity hB hW hδ hH hClock hEq T q,
    Measure.map_map hRot hG]
  exact hq

end SineBetaMom

end
