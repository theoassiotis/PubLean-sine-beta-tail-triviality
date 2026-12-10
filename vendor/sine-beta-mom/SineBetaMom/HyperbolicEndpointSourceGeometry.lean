module

public import SineBetaMom.HyperbolicEndpointSourceHorizontal
public import SineBetaMom.HyperbolicEndpointRestartHistory
public import SineBetaMom.CJGaussianReferenceDriver

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

abbrev HyperbolicEndpointGeometryPath := C(ℝ≥0,ℝ × ℝ)

/-- Stopped geometry in horizontal-position, height order. The input is
ordered as vertical Brownian driver, horizontal position path. -/
noncomputable def hyperbolicEndpointStoppedGeometry (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : HyperbolicEndpointGeometryPath where
  toFun u := (p.2 (min u T),hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) ((min u T : ℝ≥0):ℝ))
  continuous_toFun := by
    have hTime : Continuous (fun u : ℝ≥0 => min u T) := continuous_id.min continuous_const
    exact (p.2.continuous.comp hTime).prodMk
      ((continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) _).comp
        (continuous_subtype_val.comp hTime))

@[simp] theorem hyperbolicEndpointStoppedGeometry_apply (δ : ℝ) (T u : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointStoppedGeometry δ T p u =
      (p.2 (min u T),Real.exp (p.1 (min u T)-(δ+1/2)*((min u T : ℝ≥0):ℝ))) := by
  change (_,hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) ((min u T : ℝ≥0):ℝ)) = _
  simp only [hyperbolicHeight,extendOneSidedPath,Real.toNNReal_coe]

theorem measurable_hyperbolicEndpointStoppedGeometry (δ : ℝ) (T : ℝ≥0) :
    Measurable (hyperbolicEndpointStoppedGeometry δ T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  simp only [hyperbolicEndpointStoppedGeometry_apply]
  exact ((ContinuousMap.measurable_eval _).comp measurable_snd).prodMk
    (Real.continuous_exp.measurable.comp (((ContinuousMap.measurable_eval _).comp measurable_fst).sub_const _))

/-- The same geometry formed from a position-path observation on the original
four-path Brownian source. -/
noncomputable def hyperbolicEndpointSourceStoppedGeometry (δ : ℝ) (T : ℝ≥0)
    (H : HyperbolicEndpointSourceSample → OneSidedRealPath)
    (p : HyperbolicEndpointSourceSample) : HyperbolicEndpointGeometryPath :=
  hyperbolicEndpointStoppedGeometry δ T ((hyperbolicEndpointSourcePositivePair p).1,H p)

theorem measurable_hyperbolicEndpointSourceStoppedGeometry (δ : ℝ) (T : ℝ≥0)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H) :
    Measurable (hyperbolicEndpointSourceStoppedGeometry δ T H) :=
  (measurable_hyperbolicEndpointStoppedGeometry δ T).comp
    (measurable_hyperbolicEndpointSourcePositivePair.fst.prodMk hH)

/-- When the input is in Brownian-driver order, use the variance clock to
construct the horizontal position. The same map acts on stopped records. -/
noncomputable def hyperbolicEndpointClockStoppedGeometry (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : HyperbolicEndpointGeometryPath :=
  hyperbolicEndpointStoppedGeometry δ T (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)

theorem measurable_hyperbolicEndpointClockStoppedGeometry (δ : ℝ) (T : ℝ≥0) :
    Measurable (hyperbolicEndpointClockStoppedGeometry δ T) :=
  (measurable_hyperbolicEndpointStoppedGeometry δ T).comp
    (measurable_fst.prodMk (measurable_hyperbolicHorizontalClockPath δ))

/-- Stopping the clock-source drivers produces exactly the same stopped
geometry, including its values at the cutoff time. -/
theorem hyperbolicEndpointClockStoppedGeometry_of_past (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointClockStoppedGeometry δ T (hyperbolicEndpointPast (δ+1/2) T p) =
      hyperbolicEndpointClockStoppedGeometry δ T p := by
  ext1 u
  let s := min u T
  have h := hyperbolicEndpointState_at_le_of_past (δ+1/2) (show s ≤ T from min_le_right _ _) p
  change (hyperbolicEndpointStateX (δ+1/2) s (hyperbolicEndpointPast (δ+1/2) T p),
      hyperbolicEndpointStateY (δ+1/2) s (hyperbolicEndpointPast (δ+1/2) T p)) =
    (hyperbolicEndpointStateX (δ+1/2) s p,hyperbolicEndpointStateY (δ+1/2) s p)
  exact Prod.ext h.1 h.2

@[simp] theorem hyperbolicEndpointClockStoppedGeometry_at_cutoff (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointClockStoppedGeometry δ T p T =
      (hyperbolicEndpointStateX (δ+1/2) T p,hyperbolicEndpointStateY (δ+1/2) T p) := by
  change (hyperbolicEndpointStateX (δ+1/2) (min T T) p,
    hyperbolicEndpointStateY (δ+1/2) (min T T) p) = _
  rw [min_self]

/-- Evaluation of the original stopped geometry is the raw-past version
of horizontal position and the literal source height on a single event. -/
theorem ae_hyperbolicEndpointSourceStoppedGeometry_at_cutoff {μB μW : Measure OneSidedRealPath}
    (δ : ℝ) (T : ℝ≥0) {H : HyperbolicEndpointSourceSample → OneSidedRealPath}
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) :
    ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      hyperbolicEndpointSourceStoppedGeometry δ T H p T =
        (X (T:ℝ) p,hyperbolicStepHeight (hyperbolicEndpointSourceModel μB μW) (δ+1/2) (T:ℝ) p) := by
  filter_upwards [hEq] with p hp
  have hN := congrArg Prod.snd (hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p T.coe_nonneg)
  unfold hyperbolicEndpointSourceStoppedGeometry
  rw [hyperbolicEndpointStoppedGeometry_apply,min_self,hp (T:ℝ),Real.toNNReal_coe]
  unfold hyperbolicStepHeight
  rw [hN,Real.toNNReal_coe]

end SineBetaMom

end
