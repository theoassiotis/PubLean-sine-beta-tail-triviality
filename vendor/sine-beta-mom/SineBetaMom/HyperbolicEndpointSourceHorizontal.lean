module

public import SineBetaMom.HyperbolicEndpointSourceAdapted
public import SineBetaMom.HyperbolicEndpointSourceDriver
public import SineBetaMom.HyperbolicWeightedStepExistence
import SineBetaMom.CJGaussianPrefixProbability

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

private theorem measurable_sourcePositiveWeightedSum (c a b : ℝ) (n : ℕ) :
    Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (fun u => Real.exp (p.1 u.toNNReal-c*u)) a b n p.2) := by
  simp_rw [brownianUniformWeightedSum_eq_sum_range]
  refine Finset.measurable_sum _ fun j _ => ?_
  let t (i : ℕ) := phaseEulerUniformGrid a b n i
  have hv (u : ℝ) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.1 u.toNNReal) :=
    (ContinuousMap.measurable_eval u.toNNReal).comp measurable_fst
  have hw (u : ℝ) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.2 u.toNNReal) :=
    (ContinuousMap.measurable_eval u.toNNReal).comp measurable_snd
  exact (Real.continuous_exp.measurable.comp ((hv (t j)).sub_const _)).mul ((hw (t (j+1))).sub (hw (t j)))

set_option maxHeartbeats 1000000 in
/-- On the original explicit Brownian noise source, the continuous weighted
horizontal observation has a raw-past adapted version and the exact joint
clock law with the entire positive vertical path. -/
theorem exists_hyperbolicEndpointSourceHorizontal {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) (δ : ℝ) :
    let P := hyperbolicEndpointSourceModel μB μW
    ∃ (H : P.Sample → OneSidedRealPath) (X : ℝ → P.Sample → ℝ),
      Measurable H ∧
      (∀ p, X 0 p = 0) ∧
      (∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) inferInstance (X t)) ∧
      (∀ᵐ p ∂P.law, ∀ t : ℝ, X t p = H p t.toNNReal) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b →
        TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
          (fun p => (X b p-X a p) / hyperbolicStepHeight P (δ+1/2) a p)) ∧
      P.law.map (fun p => ((hyperbolicEndpointSourcePositivePair p).1,H p)) =
        (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2)) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let P := hyperbolicEndpointSourceModel μB μW
  let c := δ+1/2
  let D := hyperbolicEndpointSourcePositivePair
  have hD : MeasurePreserving D P.law (μB.prod μW) :=
    measurePreserving_hyperbolicEndpointSourcePositivePair hB hW
  let g (p : OneSidedRealPath × ℝ) := hyperbolicHeight c (extendOneSidedPath p.1) p.2
  have hG : Measurable g := by
    have hE : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
      continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
    exact (Real.continuous_exp.comp (hE.sub (continuous_snd.const_mul c))).measurable
  have hC (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    continuous_hyperbolicHeight (continuous_extendOneSidedPath p) c
  obtain ⟨Z,hZ,hZ0,hZLeft,hZLaw⟩ := exists_brownianUniformWeightedContinuousProcess
    (η := μB) hW hW hG hC
  let H := Z ∘ D
  have hH : Measurable H := hZ.comp hD.measurable
  have hH0 : ∀ᵐ p ∂P.law, H p 0 = 0 := hD.quasiMeasurePreserving.ae hZ0
  have hPair (p : P.Sample) (u : ℝ≥0) :
      ((D p).2 u,(D p).1 u) = noiseIncrement P 0 (0+(u:ℝ)) p := by
    have h0 : P.noise 0 p = (0,0) := hyperbolicEndpointSourceModel_noise_zero μB μW p
    have ht : P.noise (u:ℝ) p = ((D p).2 u,(D p).1 u) := by
      simpa only [D,Real.toNNReal_coe] using
        hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p u.coe_nonneg
    change _ = P.noise (0+(u:ℝ)) p-P.noise 0 p
    rw [zero_add,ht,h0]
    simp
  have hLeft (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c a b) atTop
        (fun p => (H p b.toNNReal-H p a.toNNReal) / hyperbolicStepHeight P c a p) := by
    let S (n : ℕ) (p : OneSidedRealPath × OneSidedRealPath) :=
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (fun u => Real.exp (p.1 u.toNNReal-c*u)) a b n p.2
    let Y (p : OneSidedRealPath × OneSidedRealPath) := Real.exp (p.1 a.toNNReal-c*a)
    let L (p : OneSidedRealPath × OneSidedRealPath) := Z p b.toNNReal - Z p a.toNNReal
    have hYm : Measurable Y := Real.continuous_exp.measurable.comp
      (((ContinuousMap.measurable_eval a.toNNReal).comp measurable_fst).sub_const (c*a))
    have hLm : Measurable L := ((ContinuousMap.measurable_eval b.toNNReal).comp hZ).sub
      ((ContinuousMap.measurable_eval a.toNNReal).comp hZ)
    have hSm (n : ℕ) : Measurable (S n) := measurable_sourcePositiveWeightedSum c a b n
    have hL : TendstoInMeasure (μB.prod μW) S atTop L := by
      simpa only [S,L,g,hyperbolicHeight,extendOneSidedPath,Real.coe_toNNReal _ ha,
        Real.coe_toNNReal _ (ha.trans hab)] using
        hZLeft a.toNNReal b.toNNReal (Real.toNNReal_mono hab)
    have hDiv := tendstoInMeasure_divide_measurable_rv hSm hYm hL
    have hPull := tendstoInMeasure_measurePreserving_comp (F := D) (f := fun n p => S n p / Y p)
      (g := fun p => L p / Y p) hD (Eventually.of_forall fun n => (hSm n).div hYm) (hLm.div hYm) hDiv
    change TendstoInMeasure P.law (fun n p => S n (D p) / Y (D p)) atTop
      (fun p => L (D p) / Y (D p)) at hPull
    refine hPull.congr (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · have hh := hyperbolicNormalizedLeftSum_eq_forwardPair c 0 ha hab n p (D p) (hPair p)
      simpa only [S,Y,sub_zero] using hh.symm
    · have hV : (P.noise a p).2 = (D p).1 a.toNNReal :=
        congrArg Prod.snd (hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p ha)
      change (H p b.toNNReal-H p a.toNNReal) / Real.exp ((D p).1 a.toNNReal-c*a) =
        (H p b.toNNReal-H p a.toNNReal) / Real.exp ((P.noise a p).2-c*a)
      rw [hV]
  have hInit (t : ℝ) (ht : 0 ≤ t) : TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c 0 t)
      atTop (fun p => H p t.toNNReal) := by
    apply (hLeft 0 t le_rfl ht).congr_right
    filter_upwards [hH0] with p hp
    change H p 0 = 0 at hp
    have h0 : P.noise 0 p = (0,0) := hyperbolicEndpointSourceModel_noise_zero μB μW p
    have hY0 : hyperbolicStepHeight P c 0 p = 1 := by
      unfold hyperbolicStepHeight
      rw [h0]
      simp
    change (H p t.toNNReal-H p (0:ℝ).toNNReal) / hyperbolicStepHeight P c 0 p = H p t.toNNReal
    rw [hY0,Real.toNNReal_zero,hp,sub_zero,div_one]
  obtain ⟨X,hX0,hX,hXH⟩ := exists_hyperbolicEndpointSourceAdaptedVersion c hH0 hInit
  refine ⟨H,X,hH,hX0,hX,hXH,?_,?_⟩
  · intro a b ha hab
    apply (hLeft a b ha hab).congr_right
    filter_upwards [hXH] with p hp
    rw [hp a,hp b]
  · let O (p : OneSidedRealPath × OneSidedRealPath) := (p.1,Z p)
    have hO : Measurable O := measurable_fst.prodMk hZ
    change ((μW.prod μW).prod (μB.prod μB)).map (O ∘ D) = _
    have hDm : Measurable D := hD.measurable
    have hDE : ((μW.prod μW).prod (μB.prod μB)).map D = μB.prod μW := hD.map_eq
    rw [← Measure.map_map hO hDm,hDE]
    simpa only [O,g,c,hyperbolicHorizontalClockPath] using hZLaw

end SineBetaMom

end
