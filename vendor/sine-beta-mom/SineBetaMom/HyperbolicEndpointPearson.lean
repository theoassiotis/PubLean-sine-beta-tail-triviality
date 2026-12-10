module

public import SineBetaMom.HyperbolicEndpointPearsonMixture
public import SineBetaMom.HyperbolicBrownianMeasurable
public import SineBetaMom.BrownianWeightedIntegralConditional

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SineBetaMom

/-- The gamma-clock Brownian evaluation realizes the same exact mixture
as a scaled independent standard normal. -/
theorem hasLaw_brownianEval_gammaVariance {μW : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    {c : ℝ} (hc : 0 < c) :
    HasLaw (fun p : ℝ × OneSidedRealPath => p.2 (hyperbolicInverseGammaVariance p.1))
      (cjPearsonLaw (c+1/2)) ((gammaMeasure c 1).prod μW) := by
  let Ev (p : ℝ × OneSidedRealPath) := p.2 (hyperbolicInverseGammaVariance p.1)
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ≥0 => p.1 p.2) := continuous_eval
  have hEv : Measurable Ev := hEval.measurable.comp
    (measurable_snd.prodMk (measurable_hyperbolicInverseGammaVariance.comp measurable_fst))
  refine ⟨hEv.aemeasurable, ?_⟩
  let M (p : ℝ × ℝ) := Real.sqrt (hyperbolicInverseGammaVariance p.1 : ℝ)*p.2
  have hM : Measurable M := measurable_inverseGammaNormalScale
  have hJ := map_prod_brownianClock_eq_of_section_gaussian (gammaMeasure c 1)
    (gaussianReal 0 1) hW hM measurable_hyperbolicInverseGammaVariance (Eventually.of_forall fun g =>
      ⟨hM.comp measurable_prodMk_left |>.aemeasurable,
        map_scaleStandardGaussian_eq_gaussianReal (hyperbolicInverseGammaVariance g)⟩)
  have hMap := congrArg (Measure.map (Prod.snd : ℝ × ℝ → ℝ)) hJ
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hM),
    Measure.map_map measurable_snd (measurable_fst.prodMk hEv)] at hMap
  exact hMap.symm.trans (map_inverseGammaNormalScale_eq_cjPearsonLaw hc)

/-- An independent Brownian observation at any clock with the given
inverse-gamma law has the exact centered Pearson law. -/
theorem hasLaw_brownianEval_of_inverseGamma {D : Type*} [MeasurableSpace D]
    {η : Measure D} {μW : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    {A : D → ℝ} (hA : Measurable A) {c : ℝ} (hc : 0 < c)
    (hClock : η.map A = (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹)) :
    HasLaw (fun p : D × OneSidedRealPath => p.2 (A p.1).toNNReal)
      (cjPearsonLaw (c+1/2)) (η.prod μW) := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let E (p : ℝ × OneSidedRealPath) := p.2 p.1.toNNReal
  let R (g : ℝ) := (2*g)⁻¹
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ≥0 => p.1 p.2) := continuous_eval
  have hE : Measurable E := hEval.measurable.comp
    (measurable_snd.prodMk (continuous_real_toNNReal.measurable.comp measurable_fst))
  have hR : Measurable R := (measurable_id.const_mul (2:ℝ)).inv
  have hL : Measurable (Prod.map A (id : OneSidedRealPath → OneSidedRealPath)) := hA.prodMap measurable_id
  have hR' : Measurable (Prod.map R (id : OneSidedRealPath → OneSidedRealPath)) := hR.prodMap measurable_id
  refine ⟨(hE.comp hL).aemeasurable, ?_⟩
  change (η.prod μW).map (E ∘ Prod.map A id) = _
  have hLMap : (η.prod μW).map (Prod.map A id) = (η.map A).prod μW := by
    rw [← Measure.map_prod_map η μW hA measurable_id, Measure.map_id]
  have hRMap : ((gammaMeasure c 1).prod μW).map (Prod.map R id) = ((gammaMeasure c 1).map R).prod μW := by
    rw [← Measure.map_prod_map (gammaMeasure c 1) μW hR measurable_id, Measure.map_id]
  rw [← Measure.map_map hE hL, hLMap, hClock, ← hRMap, Measure.map_map hE hR']
  exact (hasLaw_brownianEval_gammaVariance hW hc).map_eq

theorem measurable_hyperbolicTotalClock_path (c : ℝ) :
    Measurable (fun b : OneSidedRealPath => hyperbolicTotalClock c (extendOneSidedPath b)) := by
  change Measurable (fun b : OneSidedRealPath =>
    ∫ u, (hyperbolicHeight c (extendOneSidedPath b) u)^2 ∂(volume : Measure ℝ).restrict (Ioi 0))
  have hF : Measurable (fun a : OneSidedRealPath × ℝ =>
      (hyperbolicHeight c (extendOneSidedPath a.1) a.2)^2) :=
    (Real.continuous_exp.measurable.comp
      (measurable_extendOneSidedPath_joint.sub (measurable_snd.const_mul c))).pow_const 2
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

/-- Li–Valkó v1 Theorem 11 in the real-tilt case follows from the exact
Dufresne inverse-gamma clock law. The assumption is stated on the raw
real total clock, before the nonnegative coercion in the endpoint. -/
theorem hasLaw_hyperbolicBrownianEndpoint_of_inverseGamma {μB μW : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ)
    (hClock : μB.map (fun b : OneSidedRealPath => hyperbolicTotalClock (δ+1/2) (extendOneSidedPath b)) =
      (gammaMeasure (δ+1/2) 1).map (fun g : ℝ => (2*g)⁻¹)) :
    HasLaw (fun p : OneSidedRealPath × OneSidedRealPath => (hyperbolicBrownianDiracPath β δ p).endpoint)
      (cjPearsonLaw (δ+1)) (μB.prod μW) := by
  rw [show δ+1 = δ+1/2+1/2 by ring]
  have hc : 0 < δ+1/2 := by linarith
  exact hasLaw_brownianEval_of_inverseGamma hW (measurable_hyperbolicTotalClock_path _) hc hClock

end SineBetaMom

end
