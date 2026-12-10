module

public import SineBetaMom.HyperbolicEndpointDoobLawNormalization
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace SineBetaMom

/-- The Radon–Nikodym factor of the endpoint-conditioned stopped record
with respect to its unconditioned law. -/
noncomputable def hyperbolicEndpointDoobRatio (δ : ℝ) (t : ℝ≥0) (q : ℝ)
    (d : OneSidedRealPath × OneSidedRealPath) : ℝ≥0∞ :=
  ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d / cjPearsonDensity (δ+1) q)

theorem measurable_hyperbolicEndpointDoobRatio (δ : ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (hyperbolicEndpointDoobRatio δ t)) :=
  ((measurable_hyperbolicEndpointDoobLikelihood δ t).div
    ((continuous_cjPearsonDensity (δ+1)).measurable.comp measurable_fst)).ennreal_ofReal

/-- The ratio is exactly the Doob weight used in the checked conditioned
and reflected generator expressions, normalized at the initial state. -/
theorem hyperbolicEndpointDoobRatio_eq_weight {δ : ℝ} (hδ : -1/2 < δ) (t : ℝ≥0) (q : ℝ)
    (d : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointDoobRatio δ t q d = ENNReal.ofReal
      (hyperbolicEndpointWeight q δ (hyperbolicEndpointStateX (δ+1/2) t d)
        (hyperbolicEndpointStateY (δ+1/2) t d) / hyperbolicEndpointWeight q δ 0 1) := by
  unfold hyperbolicEndpointDoobRatio hyperbolicEndpointDoobLikelihood
  rw [cjPearsonAffineDensity_div_eq_weight_ratio hδ _ _ (hyperbolicEndpointStateY_pos _ _ _)]

/-- Kernel from the real endpoint to the stopped continuous Brownian
record at a deterministic Brownian time. -/
noncomputable def hyperbolicEndpointDoobKernel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (δ : ℝ) (t : ℝ≥0) :
    Kernel ℝ (OneSidedRealPath × OneSidedRealPath) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (hyperbolicEndpointDoobPastLaw μB μW δ t) :=
    inferInstanceAs (IsProbabilityMeasure ((μB.prod μW).map (hyperbolicEndpointPast (δ+1/2) t)))
  exact (Kernel.const ℝ (hyperbolicEndpointDoobPastLaw μB μW δ t)).withDensity
    (hyperbolicEndpointDoobRatio δ t)

theorem hyperbolicEndpointDoobKernel_apply {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (δ : ℝ) (t : ℝ≥0) (q : ℝ) :
    hyperbolicEndpointDoobKernel hB hW δ t q =
      (hyperbolicEndpointDoobPastLaw μB μW δ t).withDensity (hyperbolicEndpointDoobRatio δ t q) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (hyperbolicEndpointDoobPastLaw μB μW δ t) :=
    inferInstanceAs (IsProbabilityMeasure ((μB.prod μW).map (hyperbolicEndpointPast (δ+1/2) t)))
  unfold hyperbolicEndpointDoobKernel
  rw [Kernel.withDensity_apply _ (measurable_hyperbolicEndpointDoobRatio δ t), Kernel.const_apply]

/-- Every real endpoint has a normalized Doob kernel. -/
theorem isMarkovKernel_hyperbolicEndpointDoobKernel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    (t : ℝ≥0) : IsMarkovKernel (hyperbolicEndpointDoobKernel hB hW δ t) := by
  refine ⟨fun q => ⟨?_⟩⟩
  let a := cjPearsonDensity (δ+1) q
  have ha : 0 < a := cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) q
  have hMeas : Measurable (fun d => ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d)) :=
    ((measurable_hyperbolicEndpointDoobLikelihood δ t).comp
      (measurable_prodMk_left (x := q))).ennreal_ofReal
  rw [hyperbolicEndpointDoobKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hyperbolicEndpointDoobRatio, show ∀ x : ℝ, x/cjPearsonDensity (δ+1) q = a⁻¹*x by
    intro x; rw [div_eq_mul_inv,mul_comm], ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
  rw [lintegral_const_mul _ hMeas, lintegral_hyperbolicEndpointDoobLikelihood_eq hB hW hδ t q]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), show a⁻¹ * cjPearsonDensity (δ+1) q = 1 from inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one]

/-- Exact disintegration of the joint endpoint and stopped-record law,
with the endpoint first and the Doob kernel as the second coordinate. -/
theorem map_hyperbolicBrownianEndpoint_past_eq_compProd_DoobKernel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ)
    (t : ℝ≥0) :
    ((μB.prod μW).map (fun p => ((hyperbolicBrownianDiracPath β δ p).endpoint,
        hyperbolicEndpointPast (δ+1/2) t p))) =
      (cjPearsonLaw (δ+1)) ⊗ₘ (hyperbolicEndpointDoobKernel hB hW δ t) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let η := hyperbolicEndpointDoobPastLaw μB μW δ t
  let : IsProbabilityMeasure η := inferInstanceAs
    (IsProbabilityMeasure ((μB.prod μW).map (hyperbolicEndpointPast (δ+1/2) t)))
  let κ := Kernel.const ℝ η
  let L := hyperbolicEndpointDoobRatio δ t
  let : IsSFiniteKernel (κ.withDensity L) := Kernel.IsSFiniteKernel.withDensity κ
    (fun _ _ => ENNReal.ofReal_ne_top)
  have hMeas : Measurable (fun q => ENNReal.ofReal (cjPearsonDensity (δ+1) q)) :=
    (continuous_cjPearsonDensity (δ+1)).measurable.ennreal_ofReal
  rw [map_hyperbolicBrownianEndpoint_past_eq_withDensity hB hW β hδ t]
  change ((volume : Measure ℝ).prod η).withDensity (fun r => ENNReal.ofReal
    (hyperbolicEndpointDoobLikelihood δ t r.1 r.2)) =
    (((volume : Measure ℝ).withDensity (fun q => ENNReal.ofReal (cjPearsonDensity (δ+1) q))) ⊗ₘ (κ.withDensity L))
  rw [Measure.withDensity_compProd_withDensity hMeas (measurable_hyperbolicEndpointDoobRatio δ t)]
  rw [show (volume : Measure ℝ) ⊗ₘ κ = (volume : Measure ℝ).prod η from Measure.compProd_const]
  apply congrArg (((volume : Measure ℝ).prod η).withDensity)
  funext r
  have hPos := cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) r.1
  change _ = ENNReal.ofReal (cjPearsonDensity (δ+1) r.1) *
    ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t r.1 r.2 / cjPearsonDensity (δ+1) r.1)
  rw [← ENNReal.ofReal_mul hPos.le, mul_div_cancel₀ _ hPos.ne']

theorem standardBorel_oneSidedRealPathPair : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := by
  let : PolishSpace OneSidedRealPath := {
    toSecondCountableTopology := inferInstance,
    toIsCompletelyMetrizableSpace := inferInstance }
  exact StandardBorelSpace.prod

/-- The regular conditional law agrees almost everywhere with the
explicit positive-density Doob version. -/
theorem ae_condDistrib_hyperbolicEndpointPast_eq_doob {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ)
    (t : ℝ≥0) :
    let _ : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
    let _ : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
    let _ : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := standardBorel_oneSidedRealPathPair
    ∀ᵐ q ∂cjPearsonLaw (δ+1),
      condDistrib (hyperbolicEndpointPast (δ+1/2) t)
        (fun p => (hyperbolicBrownianDiracPath β δ p).endpoint) (μB.prod μW) q =
        (hyperbolicEndpointDoobPastLaw μB μW δ t).withDensity (hyperbolicEndpointDoobRatio δ t q) := by
  dsimp only
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := standardBorel_oneSidedRealPathPair
  let : IsMarkovKernel (hyperbolicEndpointDoobKernel hB hW δ t) := isMarkovKernel_hyperbolicEndpointDoobKernel hB hW hδ t
  have hE := (measurable_hyperbolicBrownianDiracPath β δ).2.2
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) t
  have hMap := (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW β hδ).map_eq
  have hJoint := map_hyperbolicBrownianEndpoint_past_eq_compProd_DoobKernel hB hW β hδ t
  have hAE := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hE hR
    (hJoint.trans (by rw [hMap]))
  rw [hMap] at hAE
  filter_upwards [hAE] with q hq
  exact hq.trans (hyperbolicEndpointDoobKernel_apply hB hW δ t q)

end SineBetaMom

end
