module

public import SineBetaMom.HyperbolicEndpointSourceGeometry
public import SineBetaMom.BrownianTiltPathLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private def geometryRestriction (T : ℝ≥0) (H : HyperbolicEndpointGeometryPath) : BrownianTiltPath (T:ℝ) where
  toFun t := H t.val.toNNReal
  continuous_toFun := H.continuous.comp (continuous_real_toNNReal.comp continuous_subtype_val)

private theorem measurable_geometryRestriction (T : ℝ≥0) : Measurable (geometryRestriction T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val.toNNReal

private def stoppedGeometryTime (T : ℝ≥0) (t : ℝ≥0) : Icc (0:ℝ) (T:ℝ) :=
  ⟨((min t T : ℝ≥0):ℝ),⟨(min t T).coe_nonneg,NNReal.coe_le_coe.mpr (min_le_right _ _)⟩⟩

private theorem continuous_stoppedGeometryTime (T : ℝ≥0) : Continuous (stoppedGeometryTime T) :=
  (continuous_subtype_val.comp (continuous_id.min continuous_const)).subtype_mk _

private def stoppedGeometryExtension (T : ℝ≥0) (H : BrownianTiltPath (T:ℝ)) : HyperbolicEndpointGeometryPath where
  toFun t := H (stoppedGeometryTime T t)
  continuous_toFun := H.continuous.comp (continuous_stoppedGeometryTime T)

private theorem measurable_stoppedGeometryExtension (T : ℝ≥0) : Measurable (stoppedGeometryExtension T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (stoppedGeometryTime T t)

private theorem stoppedGeometryExtension_restriction {T : ℝ≥0} (H : HyperbolicEndpointGeometryPath)
    (hStop : ∀ t, H (min t T) = H t) : stoppedGeometryExtension T (geometryRestriction T H) = H := by
  ext1 t
  change H ((↑(min t T) : ℝ).toNNReal) = H t
  rw [Real.toNNReal_coe,hStop]

/-- Finite-dimensional laws at deterministic times through the cutoff
identify laws of continuous geometries that are constant after that cutoff. -/
theorem map_hyperbolicEndpointGeometry_eq_of_finite {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ≥0}
    {F : Ω → HyperbolicEndpointGeometryPath} {G : Ω' → HyperbolicEndpointGeometryPath}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G ν)
    (hStopF : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, F ω (min t T) = F ω t)
    (hStopG : ∀ᵐ ω ∂ν, ∀ t : ℝ≥0, G ω (min t T) = G ω t)
    (hFin : ∀ (m : ℕ) (s : Fin m → ℝ≥0), (∀ i, s i ≤ T) →
      μ.map (fun ω i => F ω (s i)) = ν.map (fun ω i => G ω (s i))) :
    μ.map F = ν.map G := by
  let R := geometryRestriction T
  let E := stoppedGeometryExtension T
  have hR : Measurable R := measurable_geometryRestriction T
  have hE : Measurable E := measurable_stoppedGeometryExtension T
  have hRF := hR.comp_aemeasurable hF
  have hRG := hR.comp_aemeasurable hG
  have hComp : μ.map (R ∘ F) = ν.map (R ∘ G) :=
    map_brownianTiltPath_eq_of_finite hRF hRG fun m s =>
      hFin m (fun i => (s i).val.toNNReal) fun i =>
        (Real.toNNReal_mono (s i).property.2).trans_eq (show ((T:ℝ).toNNReal) = T from Real.toNNReal_coe)
  have hAgreeF : (E ∘ (R ∘ F)) =ᵐ[μ] F :=
    hStopF.mono fun ω hω => stoppedGeometryExtension_restriction (F ω) hω
  have hAgreeG : (E ∘ (R ∘ G)) =ᵐ[ν] G :=
    hStopG.mono fun ω hω => stoppedGeometryExtension_restriction (G ω) hω
  have hMap := congrArg (Measure.map E) hComp
  rw [hE.aemeasurable.map_map_of_aemeasurable hRF,hE.aemeasurable.map_map_of_aemeasurable hRG] at hMap
  exact (Measure.map_congr hAgreeF).symm.trans (hMap.trans (Measure.map_congr hAgreeG))

theorem hyperbolicEndpointStoppedGeometry_stop (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) (u : ℝ≥0) :
    hyperbolicEndpointStoppedGeometry δ T p (min u T) = hyperbolicEndpointStoppedGeometry δ T p u := by
  simp only [hyperbolicEndpointStoppedGeometry_apply,min_assoc,min_self]

end SineBetaMom

end
