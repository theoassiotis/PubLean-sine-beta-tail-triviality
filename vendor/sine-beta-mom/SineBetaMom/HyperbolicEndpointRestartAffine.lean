module

public import SineBetaMom.HyperbolicEndpointRestart
public import SineBetaMom.HyperbolicEndpointPearsonAffine

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

noncomputable def hyperbolicEndpointStateX (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  p.2 (hyperbolicClock c (extendOneSidedPath p.1) (t:ℝ)).toNNReal

noncomputable def hyperbolicEndpointStateY (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  hyperbolicHeight c (extendOneSidedPath p.1) (t:ℝ)

theorem measurable_hyperbolicEndpointStateX (c : ℝ) (t : ℝ≥0) :
    Measurable (hyperbolicEndpointStateX c t) :=
  measurable_extendOneSidedPath_joint.comp
    (measurable_snd.prodMk ((measurable_hyperbolicClock_path c t).comp measurable_fst))

theorem measurable_hyperbolicEndpointStateY (c : ℝ) (t : ℝ≥0) :
    Measurable (hyperbolicEndpointStateY c t) :=
  (measurable_hyperbolicHeight_path c (t:ℝ)).comp measurable_fst

theorem hyperbolicEndpointStateY_pos (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : 0 < hyperbolicEndpointStateY c t p :=
  Real.exp_pos _

theorem hyperbolicEndpointStateX_of_past (c : ℝ) (t : ℝ≥0) (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointStateX c t (hyperbolicEndpointPast c t p) = hyperbolicEndpointStateX c t p := by
  simp [hyperbolicEndpointStateX, hyperbolicEndpointPast, hyperbolicClock_of_oneSidedBrownianStop]

theorem hyperbolicEndpointStateY_of_past (c : ℝ) (t : ℝ≥0) (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointStateY c t (hyperbolicEndpointPast c t p) = hyperbolicEndpointStateY c t p :=
  hyperbolicHeight_of_oneSidedBrownianStop c t p.1

theorem hyperbolicEndpoint_eq_state_add_scale_innovation (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) :
    p.2 (hyperbolicTotalClock c (extendOneSidedPath p.1)).toNNReal =
      hyperbolicEndpointStateX c t (hyperbolicEndpointPast c t p) +
        hyperbolicEndpointStateY c t (hyperbolicEndpointPast c t p) * hyperbolicEndpointInnovation c t p := by
  rw [hyperbolicEndpointStateX_of_past, hyperbolicEndpointStateY_of_past]
  unfold hyperbolicEndpointStateX hyperbolicEndpointStateY hyperbolicEndpointInnovation
  have hY : 0 < hyperbolicHeight c (extendOneSidedPath p.1) (t:ℝ) := Real.exp_pos _
  field_simp
  ring

/-- The endpoint given the entire stopped driving record has the exact
affine Pearson density determined by the observed horizontal position
and height. This is the conditional-law rectangle identity for a fixed
Brownian time. -/
theorem map_hyperbolicEndpoint_conditional_apply_rectangle {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {c : ℝ} (hc : 0 < c) (t : ℝ≥0)
    (hClock : (μB.map (fun b => hyperbolicTotalClock c (extendOneSidedPath b))) =
      (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹))
    {A : Set (OneSidedRealPath × OneSidedRealPath)} {S : Set ℝ}
    (hA : MeasurableSet A) (hS : MeasurableSet S) :
    ((μB.prod μW).map (fun p => (hyperbolicEndpointPast c t p,
      p.2 (hyperbolicTotalClock c (extendOneSidedPath p.1)).toNNReal))) (A ×ˢ S) =
      ∫⁻ d in A, (∫⁻ r in S, ENNReal.ofReal (cjPearsonAffineDensity (c+1/2)
        (hyperbolicEndpointStateX c t d) (hyperbolicEndpointStateY c t d) r))
        ∂((μB.prod μW).map (hyperbolicEndpointPast c t)) := by
  let P := cjPearsonLaw (c+1/2)
  let : IsProbabilityMeasure P := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let F (q : (OneSidedRealPath × OneSidedRealPath) × ℝ) :=
    (q.1, hyperbolicEndpointStateX c t q.1 + hyperbolicEndpointStateY c t q.1 * q.2)
  let R := hyperbolicEndpointPast c t
  let U := hyperbolicEndpointInnovation c t
  let L (p : OneSidedRealPath × OneSidedRealPath) := (R p,U p)
  have hX := measurable_hyperbolicEndpointStateX c t
  have hY := measurable_hyperbolicEndpointStateY c t
  have hF : Measurable F := measurable_fst.prodMk
    ((hX.comp measurable_fst).add ((hY.comp measurable_fst).mul measurable_snd))
  have hL : Measurable L := (measurable_hyperbolicEndpointPast c t).prodMk
    (measurable_hyperbolicEndpointInnovation c t)
  have hE : (fun p : OneSidedRealPath × OneSidedRealPath => (R p,
      p.2 (hyperbolicTotalClock c (extendOneSidedPath p.1)).toNNReal)) = F ∘ L := by
    funext p
    exact Prod.ext rfl (hyperbolicEndpoint_eq_state_add_scale_innovation c t p)
  have hJ := hasLaw_hyperbolicEndpointRestartInnovation hB hW hc t hClock
  have hLawId : HasLaw (id : ℝ → ℝ) P P := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  rw [hE, ← Measure.map_map hF hL, hJ.map_eq]
  exact map_cjPearsonEndpoint_affine_joint_apply_rectangle _ measurable_id hLawId hX hY
    (Eventually.of_forall (hyperbolicEndpointStateY_pos c t)) hA hS

/-- At any deterministic canonical-system time in `[0,1)`, the endpoint
has the same affine conditional density, with its shift and scale equal
to the current canonical-system position and height. -/
theorem map_hyperbolicBrownianEndpoint_conditional_apply_rectangle {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    {β δ t : ℝ} (hβ : 0 < β) (hδ : -1/2 < δ) (ht : t ∈ Ico 0 1)
    (hClock : (μB.map (fun b => hyperbolicTotalClock (δ+1/2) (extendOneSidedPath b))) =
      (gammaMeasure (δ+1/2) 1).map (fun g : ℝ => (2*g)⁻¹))
    {A : Set (OneSidedRealPath × OneSidedRealPath)} {S : Set ℝ}
    (hA : MeasurableSet A) (hS : MeasurableSet S) :
    let R := hyperbolicEndpointPast (δ+1/2) (hyperbolicPhysicalTime β t).toNNReal
    ((μB.prod μW).map (fun p => (R p, (hyperbolicBrownianDiracPath β δ p).endpoint))) (A ×ˢ S) =
      ∫⁻ d in A, (∫⁻ r in S, ENNReal.ofReal (cjPearsonAffineDensity (δ+1)
        ((hyperbolicBrownianDiracPath β δ d).x t) ((hyperbolicBrownianDiracPath β δ d).y t) r))
        ∂((μB.prod μW).map R) := by
  dsimp only
  have hc : 0 < δ+1/2 := by linarith
  have hNonneg := hyperbolicPhysicalTime_nonneg hβ ht
  have hX (p : OneSidedRealPath × OneSidedRealPath) :
      hyperbolicEndpointStateX (δ+1/2) (hyperbolicPhysicalTime β t).toNNReal p =
        (hyperbolicBrownianDiracPath β δ p).x t := by
    simp only [hyperbolicEndpointStateX, hyperbolicBrownianDiracPath, hyperbolicLimitPath,
      extendOneSidedPath, Real.coe_toNNReal _ hNonneg]
  have hY (p : OneSidedRealPath × OneSidedRealPath) :
      hyperbolicEndpointStateY (δ+1/2) (hyperbolicPhysicalTime β t).toNNReal p =
        (hyperbolicBrownianDiracPath β δ p).y t := by
    simp only [hyperbolicEndpointStateY, hyperbolicBrownianDiracPath, hyperbolicLimitPath,
      Real.coe_toNNReal _ hNonneg]
  have hEndpoint (p : OneSidedRealPath × OneSidedRealPath) :
      (hyperbolicBrownianDiracPath β δ p).endpoint =
        p.2 (hyperbolicTotalClock (δ+1/2) (extendOneSidedPath p.1)).toNNReal := rfl
  simpa only [hX, hY, hEndpoint, show δ+1/2+1/2 = δ+1 by ring] using
    map_hyperbolicEndpoint_conditional_apply_rectangle hB hW hc
      (hyperbolicPhysicalTime β t).toNNReal hClock hA hS

end SineBetaMom

end
