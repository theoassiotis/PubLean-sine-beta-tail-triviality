module

public import SineBetaMom.HyperbolicEndpointDoobLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SineBetaMom

private theorem oneSidedBrownianStop_stop_of_le {s t : ℝ≥0} (hst : s ≤ t) (b : OneSidedRealPath) :
    oneSidedBrownianStop s (oneSidedBrownianStop t b) = oneSidedBrownianStop s b := by
  ext u
  simp only [oneSidedBrownianStop_apply, min_eq_left ((min_le_right u s).trans hst)]

/-- An earlier stopped record is recovered from any later stopped record. -/
theorem hyperbolicEndpointPast_comp_of_le (c : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    hyperbolicEndpointPast c s ∘ hyperbolicEndpointPast c t = hyperbolicEndpointPast c s := by
  funext p
  have hClock (b : OneSidedRealPath) :
      hyperbolicClock c (extendOneSidedPath (oneSidedBrownianStop t b)) (s:ℝ) =
        hyperbolicClock c (extendOneSidedPath b) (s:ℝ) := by
    calc
      _ = hyperbolicClock c (extendOneSidedPath (oneSidedBrownianStop s (oneSidedBrownianStop t b))) (s:ℝ) :=
        (hyperbolicClock_of_oneSidedBrownianStop c s _).symm
      _ = _ := by rw [oneSidedBrownianStop_stop_of_le hst, hyperbolicClock_of_oneSidedBrownianStop]
  have hClockLe (b : OneSidedRealPath) : hyperbolicClock c (extendOneSidedPath b) (s:ℝ) ≤
      hyperbolicClock c (extendOneSidedPath b) (t:ℝ) := by
    unfold hyperbolicClock
    exact intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((continuous_hyperbolicHeight (continuous_extendOneSidedPath b) c).pow 2).intervalIntegrable 0 (t:ℝ))
  simp only [Function.comp_apply, hyperbolicEndpointPast, hClock, oneSidedBrownianStop_stop_of_le hst,
    oneSidedBrownianStop_stop_of_le (Real.toNNReal_mono (hClockLe p.1))]

/-- Every measurable stopped-record event has continuously varying
probability under the explicit conditional version. -/
theorem continuous_hyperbolicEndpointDoobKernel_apply {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    (t : ℝ≥0) {A : Set (OneSidedRealPath × OneSidedRealPath)} (hA : MeasurableSet A) :
    Continuous (fun q => hyperbolicEndpointDoobKernel hB hW δ t q A) := by
  let η := hyperbolicEndpointDoobPastLaw μB μW δ t
  let g (q : ℝ) := ∫ d in A, hyperbolicEndpointDoobLikelihood δ t q d ∂η
  let f := cjPearsonDensity (δ+1)
  have hf (q : ℝ) : 0 < f q := cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) q
  have hg : Continuous g := continuous_setIntegral_hyperbolicEndpointDoobLikelihood hB hW hδ t A
  have hEq : (fun q => (hyperbolicEndpointDoobKernel hB hW δ t q) A) =
      (fun q => ENNReal.ofReal (g q/f q)) := by
    funext q
    have hM : Measurable (fun d => ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d)) :=
      ((measurable_hyperbolicEndpointDoobLikelihood δ t).comp
        (measurable_prodMk_left (x := q))).ennreal_ofReal
    have hInt : Integrable (hyperbolicEndpointDoobLikelihood δ t q) (η.restrict A) :=
      (integrable_hyperbolicEndpointDoobLikelihood hB hW hδ t q).restrict
    have hNonneg : 0 ≤ᵐ[η.restrict A] hyperbolicEndpointDoobLikelihood δ t q :=
      Eventually.of_forall fun d => (hyperbolicEndpointDoobLikelihood_pos hδ t q d).le
    rw [hyperbolicEndpointDoobKernel_apply, withDensity_apply _ hA]
    change (∫⁻ d in A, ENNReal.ofReal (hyperbolicEndpointDoobLikelihood δ t q d / f q) ∂η) = _
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 (hf q).le)]
    rw [lintegral_const_mul _ hM, ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp (hg.div (continuous_cjPearsonDensity _) fun q => (hf q).ne')

/-- The normalized kernel versions agree under deterministic truncation
for every proposed real endpoint. -/
theorem map_hyperbolicEndpointDoobKernel_past_of_le {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {δ : ℝ} (hδ : -1/2 < δ)
    {s t : ℝ≥0} (hst : s ≤ t) (q : ℝ) :
    (hyperbolicEndpointDoobKernel hB hW δ t q).map (hyperbolicEndpointPast (δ+1/2) s) =
      hyperbolicEndpointDoobKernel hB hW δ s q := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := standardBorel_oneSidedRealPathPair
  let E (p : OneSidedRealPath × OneSidedRealPath) := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  let R := hyperbolicEndpointPast (δ+1/2) s
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) s
  have hE := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  have hMap := (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW 1 hδ).map_eq
  have hT := condDistrib_comp (μ := μB.prod μW) hE.aemeasurable
    (measurable_hyperbolicEndpointPast (δ+1/2) t).aemeasurable hR
  rw [hyperbolicEndpointPast_comp_of_le (δ+1/2) hst, hMap] at hT
  have hAe : ∀ᵐ u ∂cjPearsonLaw (δ+1),
      (hyperbolicEndpointDoobKernel hB hW δ t u).map R = hyperbolicEndpointDoobKernel hB hW δ s u := by
    filter_upwards [hT, ae_condDistrib_hyperbolicEndpointPast_eq_doob hB hW 1 hδ s,
      ae_condDistrib_hyperbolicEndpointPast_eq_doob hB hW 1 hδ t] with u hu hsu htu
    rw [← hyperbolicEndpointDoobKernel_apply hB hW δ s u] at hsu
    rw [← hyperbolicEndpointDoobKernel_apply hB hW δ t u] at htu
    exact (hsu.symm.trans (hu.trans (by rw [Kernel.map_apply _ hR, htu]))).symm
  have hAbs : (volume : Measure ℝ) ≪ cjPearsonLaw (δ+1) :=
    withDensity_absolutelyContinuous' ((continuous_cjPearsonDensity _).measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun u => ne_of_gt (ENNReal.ofReal_pos.mpr
        (cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) u)))
  apply Measure.ext
  intro A hA
  have hEq : (fun u => (hyperbolicEndpointDoobKernel hB hW δ t u) (R ⁻¹' A)) =ᵐ[(volume : Measure ℝ)]
      (fun u => (hyperbolicEndpointDoobKernel hB hW δ s u) A) := by
    apply hAbs.ae_eq
    filter_upwards [hAe] with u hu
    rw [← Measure.map_apply hR hA, hu]
  have hContT := continuous_hyperbolicEndpointDoobKernel_apply hB hW hδ t (hR hA)
  have hContS := continuous_hyperbolicEndpointDoobKernel_apply hB hW hδ s hA
  exact (Measure.map_apply hR hA).trans
    (congrFun ((hContT.ae_eq_iff_eq (volume : Measure ℝ) hContS).mp hEq) q)

/-- A single regular conditional law of both full paths projects to the
explicit Doob kernels on a common full-measure set for any countable
family of deterministic observation times. -/
theorem ae_map_condDistrib_hyperbolicEndpoint_doob_countable {ι : Type*} [Countable ι]
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ)
    (t : ι → ℝ≥0) :
    let _ : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
    let _ : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
    let _ : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := standardBorel_oneSidedRealPathPair
    ∀ᵐ q ∂cjPearsonLaw (δ+1), ∀ i : ι,
      (condDistrib id (fun p => (hyperbolicBrownianDiracPath β δ p).endpoint) (μB.prod μW) q).map
        (hyperbolicEndpointPast (δ+1/2) (t i)) = hyperbolicEndpointDoobKernel hB hW δ (t i) q := by
  dsimp only
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := standardBorel_oneSidedRealPathPair
  apply ae_all_iff.2
  intro i
  have hE := (measurable_hyperbolicBrownianDiracPath β δ).2.2
  have hR := measurable_hyperbolicEndpointPast (δ+1/2) (t i)
  have hMap := (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW β hδ).map_eq
  have hT := condDistrib_comp (μ := μB.prod μW) hE.aemeasurable measurable_id.aemeasurable hR
  rw [Function.comp_id, hMap] at hT
  filter_upwards [hT, ae_condDistrib_hyperbolicEndpointPast_eq_doob hB hW β hδ (t i)] with q hq hDoob
  rw [← Kernel.map_apply _ hR, ← hq, hDoob, hyperbolicEndpointDoobKernel_apply]

end SineBetaMom

end
