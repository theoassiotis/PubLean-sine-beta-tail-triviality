module

public import SineBetaMom.HyperbolicEndpointSourceEndpoint

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem measurableSet_sourceEndpointLimit :
    MeasurableSet {p : OneSidedRealPath | Tendsto (fun u : ℝ≥0 => p u) atTop
      (𝓝 (hyperbolicPhysicalHorizontalEndpoint p))} := by
  let S : Set (OneSidedRealPath × ℝ) :=
    {p | Tendsto (fun u : ℝ≥0 => p.1 u) atTop (𝓝 p.2)}
  let A (n m : ℕ) : Set (OneSidedRealPath × ℝ) :=
    ⋂ u : {u : ℝ≥0 // (m : ℝ≥0) ≤ u}, {p | dist (p.1 u.val) p.2 ≤ 1/(n+1:ℝ)}
  have hA (n m : ℕ) : IsClosed (A n m) := by
    apply isClosed_iInter
    intro u
    exact isClosed_le (((continuous_eval_const u.val).comp continuous_fst).dist continuous_snd)
      continuous_const
  have hSet : S = ⋂ n : ℕ, ⋃ m : ℕ, A n m := by
    ext p
    simp only [S,A,mem_ofPred_eq,Metric.tendsto_nhds,mem_iInter,mem_iUnion,Subtype.forall]
    constructor
    · intro h n
      obtain ⟨b,hb⟩ := eventually_atTop.1 (h (1/(n+1:ℝ)) (by positivity))
      obtain ⟨m,hm⟩ := exists_nat_ge b
      exact ⟨m,fun u hu => (hb u (hm.trans hu)).le⟩
    · intro h ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m,hm⟩ := h n
      exact eventually_atTop.2 ⟨(m:ℝ≥0),fun u hu => (hm u hu).trans_lt hn⟩
  have hS : MeasurableSet S := by
    rw [hSet]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => (hA n m).measurableSet
  exact hS.preimage (measurable_id.prodMk measurable_hyperbolicPhysicalHorizontalEndpoint)

/-- On the original source the adapted horizontal process converges through
all physical times to the measurable endpoint. -/
theorem ae_tendsto_hyperbolicEndpointSourceHorizontal_atTop {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath} (hH : Measurable H)
    (hLaw : (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)))
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) :
    ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      Tendsto (fun t : ℝ => X t p) atTop (𝓝 (hyperbolicPhysicalHorizontalEndpoint (H p))) := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let G (p : OneSidedRealPath × OneSidedRealPath) := hyperbolicHorizontalClockPath δ p.1 p.2
  have hG : Measurable G := measurable_hyperbolicHorizontalClockPath δ
  have hMarg := congrArg (Measure.map (Prod.snd : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)) hLaw
  change (Measure.map _ ((hyperbolicEndpointSourceModel μB μW).law.map
      (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)))) =
    Measure.map _ ((μB.prod μW).map (fun p => (p.1,G p))) at hMarg
  rw [Measure.map_map measurable_snd (measurable_hyperbolicEndpointSourcePositivePair.fst.prodMk hH),
    Measure.map_map measurable_snd (measurable_fst.prodMk hG)] at hMarg
  change (hyperbolicEndpointSourceModel μB μW).law.map H = (μB.prod μW).map G at hMarg
  have hGood : ∀ᵐ p ∂μB.prod μW, Tendsto (fun u : ℝ≥0 => G p u) atTop
      (𝓝 (hyperbolicPhysicalHorizontalEndpoint (G p))) := by
    filter_upwards [ae_tendsto_hyperbolicHorizontalClockPath_atTop hB (μW := μW) hδ] with p hp
    rw [hyperbolicPhysicalHorizontalEndpoint_eq_of_tendsto hp]
    exact hp
  have hMeas := measurableSet_sourceEndpointLimit
  have hAE := (ae_map_iff hG.aemeasurable hMeas).2 hGood
  rw [← hMarg] at hAE
  have hHlim := (ae_map_iff hH.aemeasurable hMeas).1 hAE
  filter_upwards [hEq,hHlim] with p hp hlim
  simp only [hp]
  exact hlim.comp tendsto_real_toNNReal_atTop

end SineBetaMom

end
