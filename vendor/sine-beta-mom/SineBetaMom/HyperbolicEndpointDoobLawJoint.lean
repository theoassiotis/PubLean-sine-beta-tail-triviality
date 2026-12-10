module

public import SineBetaMom.HyperbolicEndpointDoobLawDensity
public import SineBetaMom.HyperbolicClockLaplace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SineBetaMom

/-- The unconditioned law of the stopped driving record at Brownian time
`t`, retaining both Brownian path coordinates. -/
noncomputable def hyperbolicEndpointDoobPastLaw (μB μW : Measure OneSidedRealPath) (δ : ℝ) (t : ℝ≥0) :
    Measure (OneSidedRealPath × OneSidedRealPath) :=
  (μB.prod μW).map (hyperbolicEndpointPast (δ+1/2) t)

/-- The exact endpoint likelihood from the position and height that can
be read from the stopped path pair. -/
noncomputable def hyperbolicEndpointDoobLikelihood (δ : ℝ) (t : ℝ≥0)
    (q : ℝ) (d : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  cjPearsonAffineDensity (δ+1) (hyperbolicEndpointStateX (δ+1/2) t d)
    (hyperbolicEndpointStateY (δ+1/2) t d) q

theorem measurable_hyperbolicEndpointDoobLikelihood (δ : ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (hyperbolicEndpointDoobLikelihood δ t)) :=
  (measurable_cjPearsonAffineDensity_uncurry (δ+1)).comp (measurable_fst.prodMk
    (((measurable_hyperbolicEndpointStateX (δ+1/2) t).prodMk
      (measurable_hyperbolicEndpointStateY (δ+1/2) t)).comp measurable_snd))

/-- Joint pushforward of the actual endpoint and past record, with the
endpoint-coordinate density relative to Lebesgue measure. -/
theorem map_hyperbolicBrownianEndpoint_past_eq_withDensity {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (β : ℝ) {δ : ℝ}
    (hδ : -1/2 < δ) (t : ℝ≥0) :
    ((μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath β δ p).endpoint,
      hyperbolicEndpointPast (δ+1/2) t p))) =
      ((volume : Measure ℝ).prod (hyperbolicEndpointDoobPastLaw μB μW δ t)).withDensity
        (fun r => ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t r.1 r.2)) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let η := hyperbolicEndpointDoobPastLaw μB μW δ t
  let R := hyperbolicEndpointPast (δ+1/2) t
  let E (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath β δ p).endpoint
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) t
  have hE := (measurable_hyperbolicBrownianDiracPath β δ).2.2
  let L (r : ℝ × (OneSidedRealPath × OneSidedRealPath)) := ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t r.1 r.2)
  have hL : Measurable L := (measurable_hyperbolicEndpointDoobLikelihood δ t).ennreal_ofReal
  change ((μB.prod μW).map (fun p => (E p,R p))) = ((volume : Measure ℝ).prod η).withDensity L
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure ((μB.prod μW).map R))
  apply Measure.ext_prod
  intro S A hS hA
  have hRev : ((μB.prod μW).map (fun p => (E p,R p))) (S ×ˢ A) =
      ((μB.prod μW).map (fun p => (R p,E p))) (A ×ˢ S) := by
    rw [Measure.map_apply (hE.prodMk hR) (hS.prod hA), Measure.map_apply (hR.prodMk hE) (hA.prod hS)]
    congr 1
    ext p
    exact and_comm
  have hc : 0 < δ+1/2 := by linarith
  have hD := map_hyperbolicTotalClock_eq_inverseGamma hB hc
  have hRect := map_hyperbolicEndpoint_conditional_apply_rectangle hB hW hc t hD hA hS
  have hEp (p : OneSidedRealPath × OneSidedRealPath) :
      p.2 (hyperbolicTotalClock (δ+1/2) (extendOneSidedPath p.1)).toNNReal = E p := rfl
  rw [hRev, withDensity_apply _ (hS.prod hA), setLIntegral_prod _ hL.aemeasurable]
  calc
    _ = ∫⁻ d in A, ∫⁻ q in S, L (q,d) ∂volume ∂η := by
      simpa only [hEp, L, R, η, hyperbolicEndpointDoobPastLaw, hyperbolicEndpointDoobLikelihood,
        show δ+1/2+1/2 = δ+1 by ring] using hRect
    _ = _ := (lintegral_lintegral_swap (f := fun q d => L (q,d)) hL.aemeasurable).symm

/-- Integrating out the stopped record gives the original endpoint
likelihood, as an equality almost everywhere for Lebesgue measure. -/
theorem ae_lintegral_hyperbolicEndpointDoobLikelihood_eq {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ}
    (hδ : -1/2 < δ) (t : ℝ≥0) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      (∫⁻ d, ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d)
        ∂(hyperbolicEndpointDoobPastLaw μB μW δ t)) = ENNReal.ofReal (cjPearsonDensity (δ+1) q) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let η := hyperbolicEndpointDoobPastLaw μB μW δ t
  let R := hyperbolicEndpointPast (δ+1/2) t
  let E (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  let L (r : ℝ × (OneSidedRealPath × OneSidedRealPath)) := ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t r.1 r.2)
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure ((μB.prod μW).map R))
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) t
  have hE := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hL : Measurable L := (measurable_hyperbolicEndpointDoobLikelihood δ t).ennreal_ofReal
  have hNorm := (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW 1 hδ).map_eq
  have hJoint := map_hyperbolicBrownianEndpoint_past_eq_withDensity hB hW 1 hδ t
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
  · exact hL.lintegral_prod_right'
  · exact (continuous_cjPearsonDensity (δ+1)).measurable.ennreal_ofReal
  intro S hS _
  have hMarg : ((μB.prod μW).map (fun p => (E p,R p))) (S ×ˢ (univ : Set (OneSidedRealPath × OneSidedRealPath))) =
      ((μB.prod μW).map E) S := by
    rw [Measure.map_apply (hE.prodMk hR) (hS.prod MeasurableSet.univ), Measure.map_apply hE hS]
    congr 1
    ext p
    simp
  rw [hNorm, cjPearsonLaw, withDensity_apply _ hS] at hMarg
  rw [hJoint, withDensity_apply _ (hS.prod MeasurableSet.univ), setLIntegral_prod _ hL.aemeasurable] at hMarg
  simpa only [Measure.restrict_univ] using hMarg

end SineBetaMom

end
