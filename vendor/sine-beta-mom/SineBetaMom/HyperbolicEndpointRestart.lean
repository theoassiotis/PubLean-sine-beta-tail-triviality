module

public import SineBetaMom.HyperbolicEndpointRestartObservation
import Mathlib.Probability.Independence.Integration

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

private theorem lintegral_hyperbolicRestartGaussian {μB μW : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {c : ℝ} (hc : 0 < c)
    (hClock : (μB.map (fun b => hyperbolicTotalClock c (extendOneSidedPath b))) =
      (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ b, gaussianReal 0 (hyperbolicTotalClock c (extendOneSidedPath b)).toNNReal S ∂μB) =
      cjPearsonLaw (c+1/2) S := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let A (b : OneSidedRealPath) := (hyperbolicTotalClock c (extendOneSidedPath b)).toNNReal
  let E (p : OneSidedRealPath × OneSidedRealPath) := p.2 (A p.1)
  have hA : Measurable A := continuous_real_toNNReal.measurable.comp (measurable_hyperbolicTotalClock_path c)
  have hE : Measurable E := (continuous_eval (X := ℝ≥0) (Y := ℝ)).measurable.comp
    (measurable_snd.prodMk (hA.comp measurable_fst))
  have hL := hasLaw_brownianEval_of_inverseGamma hW (measurable_hyperbolicTotalClock_path c) hc hClock
  have hEq : (μB.prod μW).map E = cjPearsonLaw (c+1/2) := hL.map_eq
  rw [← hEq, Measure.map_apply hE hS, Measure.prod_apply (hE hS)]
  apply lintegral_congr
  intro b
  change gaussianReal 0 (A b) S = μW ((fun w : OneSidedRealPath => w (A b)) ⁻¹' S)
  rw [← Measure.map_apply (ContinuousMap.measurable_eval (A b)) hS, (hW.hasLaw_eval (A b)).map_eq]

/-- At every deterministic Brownian time, the standardized endpoint
innovation has the centered Pearson law independently of the entire pair
of stopped Brownian paths. The raw Dufresne clock law is an explicit input. -/
theorem hasLaw_hyperbolicEndpointRestartInnovation {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW) {c : ℝ} (hc : 0 < c) (t : ℝ≥0)
    (hClock : (μB.map (fun b => hyperbolicTotalClock c (extendOneSidedPath b))) =
      (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹)) :
    HasLaw (fun p => (hyperbolicEndpointPast c t p, hyperbolicEndpointInnovation c t p))
      (((μB.prod μW).map (hyperbolicEndpointPast c t)).prod (cjPearsonLaw (c+1/2))) (μB.prod μW) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjPearsonLaw (c+1/2)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let R := hyperbolicEndpointPast c t
  let U := hyperbolicEndpointInnovation c t
  let L (p : OneSidedRealPath × OneSidedRealPath) := (R p,U p)
  have hR : Measurable R := measurable_hyperbolicEndpointPast c t
  have hU : Measurable U := measurable_hyperbolicEndpointInnovation c t
  have hL : Measurable L := hR.prodMk hU
  let : IsProbabilityMeasure ((μB.prod μW).map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  refine ⟨hL.aemeasurable, Measure.ext_prod ?_⟩
  intro A S hA hS
  let a (b : OneSidedRealPath) := (hyperbolicClock c (extendOneSidedPath b) (t:ℝ)).toNNReal
  let F (p : OneSidedRealPath × OneSidedRealPath) := (p.1,oneSidedBrownianStop (a p.1) p.2)
  let K (b : OneSidedRealPath) := μW (Prod.mk b ⁻¹' (F ⁻¹' A))
  let V (b : OneSidedRealPath) := (hyperbolicTotalClock c (extendOneSidedPath b)).toNNReal
  let G (b : OneSidedRealPath) := gaussianReal 0 (V b) S
  have hMa : Measurable a := continuous_real_toNNReal.measurable.comp (measurable_hyperbolicClock_path c t)
  have hF : Measurable F := measurable_fst.prodMk (measurable_oneSidedBrownianStop_joint.comp
    ((hMa.comp measurable_fst).prodMk measurable_snd))
  have hK : Measurable K := measurable_measure_prodMk_left (hF hA)
  have hV : Measurable V := continuous_real_toNNReal.measurable.comp (measurable_hyperbolicTotalClock_path c)
  have hG : Measurable G := (Measure.measurable_coe hS).comp
    (measurable_gaussianReal.comp (measurable_const.prodMk hV))
  have hSection (b : OneSidedRealPath) :
      μW (Prod.mk b ⁻¹' (R ⁻¹' A)) = K (oneSidedBrownianStop t b) := by
    congr 1
    ext w
    simp only [mem_preimage, R, F, a, hyperbolicEndpointPast, hyperbolicClock_of_oneSidedBrownianStop]
  have hSections : ∀ᵐ b ∂μB,
      μW (Prod.mk b ⁻¹' (L ⁻¹' (A ×ˢ S))) =
        K (oneSidedBrownianStop t b) * G (oneSidedBrownianShift t b) := by
    filter_upwards [ae_hasLaw_hyperbolicEndpointRestart_given_vertical hB hW hc t] with b hb
    let T := (Prod.mk (oneSidedBrownianStop t b)) ⁻¹' A
    have hT : MeasurableSet T := measurable_prodMk_left hA
    let H (w : OneSidedRealPath) := (oneSidedBrownianStop (a b) w, U (b,w))
    have hH : Measurable H := (measurable_oneSidedBrownianStop (a b)).prodMk (hU.comp measurable_prodMk_left)
    have hLeft : Prod.mk b ⁻¹' (L ⁻¹' (A ×ˢ S)) = H ⁻¹' (T ×ˢ S) := by
      ext w
      simp [L, H, T, R, a, hyperbolicEndpointPast]
    have hPast : (μW.map (oneSidedBrownianStop (a b))) T = K (oneSidedBrownianStop t b) := by
      rw [Measure.map_apply (measurable_oneSidedBrownianStop (a b)) hT, ← hSection]
      congr 1
    change HasLaw H ((μW.map (oneSidedBrownianStop (a b))).prod
      (gaussianReal 0 (V (oneSidedBrownianShift t b)))) μW at hb
    rw [hLeft, ← Measure.map_apply hH (hT.prod hS), hb.map_eq, Measure.prod_prod, hPast]
  have hPastMass : ((μB.prod μW).map R) A = ∫⁻ b, K (oneSidedBrownianStop t b) ∂μB := by
    rw [Measure.map_apply hR hA, Measure.prod_apply (hR hA)]
    exact lintegral_congr hSection
  have hInd := (indepFun_oneSidedBrownianStop_shift hB t).comp hK hG
  have hFactor := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hK.comp (measurable_oneSidedBrownianStop t)) (hG.comp (measurable_oneSidedBrownianShift t)) hInd
  have hGaussianMass : (∫⁻ b, G (oneSidedBrownianShift t b) ∂μB) = cjPearsonLaw (c+1/2) S :=
    ((measurePreserving_oneSidedBrownianShift hB t).lintegral_comp hG).trans
      (lintegral_hyperbolicRestartGaussian hW hc hClock hS)
  rw [Measure.map_apply hL (hA.prod hS), Measure.prod_apply (hL (hA.prod hS)),
    Measure.prod_prod, hPastMass, ← hGaussianMass]
  exact (lintegral_congr_ae hSections).trans hFactor

end SineBetaMom

end
