module

public import SineBetaDLR.BoundaryTripleEntropyMoment

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The endpoint term in the finite signed Stieltjes identity (47). -/
def finiteBoundaryEndpoint (side : BoundarySide) (L T : ℝ)
    (p : Configuration × Configuration) : ℝ :=
  ∫ s in Ioo 0 L, boundaryInteriorDiscrepancy side L (p,s) *
    boundaryExteriorDiscrepancy side L (p,T) / (s + T)

/-- The bilinear term from (47), with the exterior variable at most `T`. -/
def finiteBoundarySideTail (side : BoundarySide) (L T : ℝ)
    (p : Configuration × Configuration) : ℝ :=
  ∫ st in {z : ℝ × ℝ | z.2 ≤ T}, exteriorDiscrepancyIntegrand
    (boundaryInteriorDiscrepancy side L) (boundaryExteriorDiscrepancy side L) (p,st)
    ∂exteriorTailMeasure L

theorem measurable_finiteBoundaryEndpoint (side : BoundarySide) (L T : ℝ) :
    Measurable (finiteBoundaryEndpoint side L T) := by
  have hD : Measurable (fun x : (Configuration × Configuration) × ℝ =>
      boundaryExteriorDiscrepancy side L (x.1,T)) :=
    (measurable_boundaryExteriorDiscrepancy side L).comp
    (measurable_fst.prodMk (measurable_const (a := T)))
  have hF : Measurable (fun x : (Configuration × Configuration) × ℝ =>
      boundaryInteriorDiscrepancy side L x * boundaryExteriorDiscrepancy side L (x.1,T) /
        (x.2 + T)) :=
    ((measurable_boundaryInteriorDiscrepancy side L).mul hD).div (measurable_snd.add_const T)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_finiteBoundarySideTail (side : BoundarySide) (L T : ℝ) :
    Measurable (finiteBoundarySideTail side L T) := by
  let : SFinite (exteriorTailMeasure L) := by unfold exteriorTailMeasure; infer_instance
  exact (measurable_exteriorDiscrepancyIntegrand (measurable_boundaryInteriorDiscrepancy side L)
    (measurable_boundaryExteriorDiscrepancy side L)).stronglyMeasurable.integral_prod_right'.measurable

theorem tendsto_lintegral_abs_finiteBoundaryEndpoint {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    Tendsto (fun T : ℝ => ∫⁻ p, ENNReal.ofReal |finiteBoundaryEndpoint side L T p|
      ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_lintegral_boundarySideEndpoint hβ hL hS hI hLinear hCircular side)
    (Eventually.of_forall fun _ => zero_le)
  exact Eventually.of_forall fun T => lintegral_mono fun p => by
    simpa only [finiteBoundaryEndpoint, ← Real.enorm_eq_ofReal_abs] using
      (enorm_integral_le_lintegral_enorm
        (μ := volume.restrict (Ioo (0 : ℝ) L)) (fun s =>
          boundaryInteriorDiscrepancy side L (p,s) *
            boundaryExteriorDiscrepancy side L (p,T) / (s+T)))

/-- The finite bilinear integral tends in absolute first moment to its
infinite-cutoff version under the joint replacement law. -/
theorem tendsto_lintegral_abs_finiteBoundarySideTail_sub {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    Tendsto (fun T : ℝ => ∫⁻ p, ENNReal.ofReal
      |finiteBoundarySideTail side L T p - boundarySideTail side L p|
      ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  let μ := circularReplacementJoint P β hL
  let ν := exteriorTailMeasure L
  let : IsProbabilityMeasure μ := circularReplacementJoint_probability hβ hL
  let : SFinite ν := by dsimp [ν, exteriorTailMeasure]; infer_instance
  let f := exteriorDiscrepancyIntegrand
    (boundaryInteriorDiscrepancy side L) (boundaryExteriorDiscrepancy side L)
  have hf : Measurable f := measurable_exteriorDiscrepancyIntegrand
    (measurable_boundaryInteriorDiscrepancy side L) (measurable_boundaryExteriorDiscrepancy side L)
  obtain ⟨_, _, _, _, hBounds⟩ := boundarySideTail_integrable hβ hS hI hLinear hCircular
  have hInt : Integrable f (μ.prod ν) := (hBounds hL side).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_lintegral_boundarySideTail_remainder hβ hL hS hI hLinear hCircular side)
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun T => ?_
  let K : Set (ℝ × ℝ) := {z | z.2 ≤ T}
  have hK : MeasurableSet K := measurableSet_le measurable_snd measurable_const
  have hIndicator (p : Configuration × Configuration) (st : ℝ × ℝ) :
      {z : (Configuration × Configuration) × (ℝ × ℝ) | T < z.2.2}.indicator
        (fun z => ENNReal.ofReal |f z|) (p,st) =
      Kᶜ.indicator (fun z => ENNReal.ofReal |f (p,z)|) st := by
    simp [K, Set.indicator, not_le]
  have hAbs : Measurable (fun z : (Configuration × Configuration) × (ℝ × ℝ) =>
      {x | T < x.2.2}.indicator (fun x => ENNReal.ofReal |f x|) z) := by
    exact (show Measurable (fun x => ENNReal.ofReal |f x|) by
      simpa only [Real.norm_eq_abs] using hf.norm.ennreal_ofReal).indicator
        (measurableSet_lt measurable_const measurable_snd.snd)
  rw [lintegral_prod _ hAbs.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hInt.prod_right_ae] with p hp
  simp_rw [hIndicator]
  rw [lintegral_indicator hK.compl]
  change ENNReal.ofReal |(∫ st in K, f (p,st) ∂ν) - ∫ st, f (p,st) ∂ν| ≤
    ∫⁻ st in Kᶜ, ENNReal.ofReal |f (p,st)| ∂ν
  rw [← integral_add_compl hK hp, sub_add_cancel_left, abs_neg]
  simpa only [← Real.enorm_eq_ofReal_abs] using
    enorm_integral_le_lintegral_enorm (μ := ν.restrict Kᶜ) (fun st => f (p,st))

end
end SineBetaDLR
end
