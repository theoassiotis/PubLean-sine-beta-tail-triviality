module

public import SineBetaMom.HyperbolicEndpointDoobLawJoint

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SineBetaMom

/-- The inverse height at a deterministic Brownian time has finite mean
under the stopped driving record. -/
theorem integrable_hyperbolicEndpointDoob_inverseHeight {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (δ : ℝ) (t : ℝ≥0) :
    Integrable (fun d => (hyperbolicEndpointStateY (δ+1/2) t d)⁻¹)
      (hyperbolicEndpointDoobPastLaw μB μW δ t) := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let g (d : OneSidedRealPath × OneSidedRealPath) := (hyperbolicEndpointStateY (δ+1/2) t d)⁻¹
  let R := hyperbolicEndpointPast (δ+1/2) t
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) t
  have hG : Measurable g := (measurable_hyperbolicEndpointStateY (δ+1/2) t).inv
  have hI : Integrable (fun b : OneSidedRealPath => Real.exp ((-1:ℝ)*b t)) μB :=
    (hB.hasLaw_eval t).integrable_fun_comp (integrable_exp_mul_gaussianReal (-1))
  have hProd := (hI.const_mul (Real.exp ((δ+1/2)*(t:ℝ)))).comp_fst μW
  change Integrable g ((μB.prod μW).map R)
  rw [integrable_map_measure hG.aestronglyMeasurable hR.aemeasurable]
  convert hProd using 1
  funext d
  change (hyperbolicEndpointStateY (δ+1/2) t (hyperbolicEndpointPast (δ+1/2) t d))⁻¹ = _
  rw [hyperbolicEndpointStateY_of_past]
  simp only [hyperbolicEndpointStateY, hyperbolicHeight, extendOneSidedPath, Real.toNNReal_coe,
    ← Real.exp_neg, ← Real.exp_add, neg_one_mul]
  congr 1
  ring

theorem hyperbolicEndpointDoobLikelihood_pos {δ : ℝ} (hδ : -1/2 < δ) (t : ℝ≥0)
    (q : ℝ) (d : OneSidedRealPath × OneSidedRealPath) : 0 < hyperbolicEndpointDoobLikelihood δ t q d :=
  cjPearsonAffineDensity_pos_of_half_lt (by linarith) (hyperbolicEndpointStateY_pos _ _ _)

private theorem norm_hyperbolicEndpointDoobLikelihood_le {δ : ℝ} (hδ : -1/2 < δ) (t : ℝ≥0)
    (q : ℝ) (d : OneSidedRealPath × OneSidedRealPath) :
    ‖hyperbolicEndpointDoobLikelihood δ t q d‖ ≤
      cjPearsonDensity (δ+1) 0 * (hyperbolicEndpointStateY (δ+1/2) t d)⁻¹ := by
  rw [Real.norm_of_nonneg (hyperbolicEndpointDoobLikelihood_pos hδ t q d).le, mul_comm]
  exact cjPearsonAffineDensity_le_inv_height (by linarith) (hyperbolicEndpointStateY_pos _ _ _)

theorem integrable_hyperbolicEndpointDoobLikelihood {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ}
    (hδ : -1/2 < δ) (t : ℝ≥0) (q : ℝ) :
    Integrable (hyperbolicEndpointDoobLikelihood δ t q) (hyperbolicEndpointDoobPastLaw μB μW δ t) :=
  ((integrable_hyperbolicEndpointDoob_inverseHeight hB hW δ t).const_mul _).mono'
    (((measurable_hyperbolicEndpointDoobLikelihood δ t).comp measurable_prodMk_left).aestronglyMeasurable)
    (Eventually.of_forall (norm_hyperbolicEndpointDoobLikelihood_le hδ t q))

/-- Expectations of an endpoint likelihood against fixed stopped-record
conditions depend continuously on the proposed real endpoint. -/
theorem continuous_setIntegral_hyperbolicEndpointDoobLikelihood {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ}
    (hδ : -1/2 < δ) (t : ℝ≥0) (A : Set (OneSidedRealPath × OneSidedRealPath)) :
    Continuous (fun q => ∫ d in A, (hyperbolicEndpointDoobLikelihood δ t q d)
      ∂(hyperbolicEndpointDoobPastLaw μB μW δ t)) := by
  apply continuous_of_dominated
  · intro q
    exact ((measurable_hyperbolicEndpointDoobLikelihood δ t).comp measurable_prodMk_left).aestronglyMeasurable
  · exact fun q => Eventually.of_forall (norm_hyperbolicEndpointDoobLikelihood_le hδ t q)
  · exact ((integrable_hyperbolicEndpointDoob_inverseHeight hB hW δ t).const_mul _).restrict
  · exact Eventually.of_forall fun d => continuous_cjPearsonAffineDensity_endpoint _ _ _

/-- The endpoint likelihood integrates to the marginal density at every
real endpoint value. Continuity upgrades the almost-everywhere identity. -/
theorem lintegral_hyperbolicEndpointDoobLikelihood_eq {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ}
    (hδ : -1/2 < δ) (t : ℝ≥0) (q : ℝ) :
    (∫⁻ d, ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d)
      ∂(hyperbolicEndpointDoobPastLaw μB μW δ t)) = ENNReal.ofReal (cjPearsonDensity (δ+1) q) := by
  let η := hyperbolicEndpointDoobPastLaw μB μW δ t
  let F (q : ℝ) := ∫ d, hyperbolicEndpointDoobLikelihood δ t q d ∂η
  have hC : Continuous F := by
    simpa only [Measure.restrict_univ] using
      continuous_setIntegral_hyperbolicEndpointDoobLikelihood hB hW hδ t univ
  have hNF (q : ℝ) : 0 ≤ F q :=
    integral_nonneg fun d => (hyperbolicEndpointDoobLikelihood_pos hδ t q d).le
  have hL (q : ℝ) : ENNReal.ofReal (F q) =
      ∫⁻ d, ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d) ∂η :=
    ofReal_integral_eq_lintegral_ofReal (integrable_hyperbolicEndpointDoobLikelihood hB hW hδ t q)
      (Eventually.of_forall fun d => (hyperbolicEndpointDoobLikelihood_pos hδ t q d).le)
  have hAe : F =ᵐ[(volume : Measure ℝ)] cjPearsonDensity (δ+1) := by
    filter_upwards [ae_lintegral_hyperbolicEndpointDoobLikelihood_eq hB hW hδ t] with q hq
    have hq' := congrArg ENNReal.toReal ((hL q).trans hq)
    rwa [ENNReal.toReal_ofReal (hNF q), ENNReal.toReal_ofReal
      (cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) q).le] at hq'
  have hEq := (hC.ae_eq_iff_eq (volume : Measure ℝ) (continuous_cjPearsonDensity (δ+1))).mp hAe
  rw [← hL q, hEq]

end SineBetaMom

end
