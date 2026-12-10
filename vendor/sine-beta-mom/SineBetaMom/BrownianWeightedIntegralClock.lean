module

public import SineBetaMom.BrownianWeightedIntegralL2
public import SineBetaMom.BrownianWeightedIntegralVersion
public import SineBetaMom.HyperbolicBrownianPath
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- The fixed-interval stochastic integral with a continuous random
weight independent of the Brownian driver has a jointly measurable version.
Conditional on the weight environment, it is the L² limit of the uniform
left sums. Its law jointly with the environment is Brownian evaluation
at the integrated squared weight. -/
theorem exists_joint_brownianUniformWeightedIntegral {D : Type*}
    [MeasurableSpace D] {η : Measure D} [IsProbabilityMeasure η]
    {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ I : D × OneSidedRealPath → ℝ, Measurable I ∧
      (∀ᵐ d ∂η, MemLp (fun p => I (d,p)) 2 μ ∧
        Tendsto (fun n => eLpNorm (fun p =>
          brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
            (fun u => g (d,u)) a b n p - I (d,p)) 2 μ) atTop (𝓝 0)) ∧
      TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) a b n p.2) atTop I ∧
      (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, I p)) =
        (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, p.2
          (Real.toNNReal (∫ u in a..b, g (p.1,u)^2)))) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let B (u : ℝ≥0) (p : OneSidedRealPath) := p u
  let S (n : ℕ) (p : D × OneSidedRealPath) :=
    brownianUniformWeightedSum B (fun u => g (p.1,u)) a b n p.2
  let A (d : D) := Real.toNNReal (∫ u in a..b, g (d,u)^2)
  have hAM : Measurable A := by
    apply continuous_real_toNNReal.measurable.comp
    simp only [intervalIntegral.integral_of_le hab]
    exact ((hG.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc a b))).measurable
  have hS (n : ℕ) : Measurable (S n) := by
    have he (p : D × OneSidedRealPath) :=
      brownianUniformWeightedSum_eq_sum_range B (fun u => g (p.1,u)) a b n p.2
    change Measurable (fun p : D × OneSidedRealPath =>
      brownianUniformWeightedSum B (fun u => g (p.1,u)) a b n p.2)
    simp_rw [he]
    apply Finset.measurable_fun_sum
    intro i _
    exact (hG.comp (measurable_fst.prodMk measurable_const)).mul
      (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval _).comp measurable_snd))
  have hF : ∀ᵐ d ∂η, ∃ X : OneSidedRealPath → ℝ,
      MemLp X 2 μ ∧ Tendsto (fun n => eLpNorm (fun p => S n (d,p) - X p) 2 μ) atTop (𝓝 0) := by
    filter_upwards [hC] with d hd
    obtain ⟨X, hX, _, hT⟩ := exists_brownianUniformWeightedIntegral hμ hd ha hab
    exact ⟨X, hX, hT⟩
  have hFiber : ∀ᵐ d ∂η, ∃ X : OneSidedRealPath → ℝ,
      TendstoInMeasure μ (fun n p => S n (d,p)) atTop X := by
    filter_upwards [hF] with d hd
    obtain ⟨X, _, hT⟩ := hd
    exact ⟨X, tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hT⟩
  obtain ⟨I,hI,hLimit⟩ := exists_measurable_of_section_tendstoInMeasure S hS hFiber
  refine ⟨I, hI, ?_, tendstoInMeasure_prod_of_section_tendstoInMeasure hS hI hLimit, ?_⟩
  · filter_upwards [hF,hLimit] with d hFd hId
    obtain ⟨X,hX,hTX⟩ := hFd
    have hEq : X =ᵐ[μ] (fun p => I (d,p)) :=
      tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hTX) hId
    refine ⟨(memLp_congr_ae hEq).1 hX, hTX.congr fun n => ?_⟩
    exact eLpNorm_congr_ae (hEq.mono fun p hp => congrArg (fun v => S n (d,p)-v) hp)
  · refine map_prod_brownianClock_eq_of_weightedLimits η hμ hν hI hAM
      (N := fun n => n) (t := fun n i => (phaseEulerUniformGrid a b n i.val).toNNReal)
      (fun n _ _ hij => Real.toNNReal_mono (monotone_phaseEulerUniformGrid hab n
        (Fin.le_iff_val_le_val.mp hij)))
      (fun n d i => g (d, phaseEulerUniformGrid a b n i.val)) ?_
    filter_upwards [hLimit,hC] with d hd hc
    exact ⟨hd, tendsto_brownianUniformWeightedVariance hc ha hab⟩

/-- At every fixed physical time in the real-tilt diffusion, the horizontal
Itô left-sum limit and the Brownian variance-clock observation have the same
law jointly with the full vertical Brownian path. -/
theorem exists_hyperbolicHorizontal_brownianClock {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    (δ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ I : OneSidedRealPath × OneSidedRealPath → ℝ, Measurable I ∧
      (∀ᵐ p ∂μ, MemLp (fun q => I (p,q)) 2 ν ∧
        Tendsto (fun n => eLpNorm (fun q =>
          brownianUniformWeightedSum (fun s (r : OneSidedRealPath) => r s)
            (hyperbolicHeight (δ+1/2) (extendOneSidedPath p)) 0 u n q - I (p,q)) 2 ν)
          atTop (𝓝 0)) ∧
      TendstoInMeasure (μ.prod ν) (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun s (q : OneSidedRealPath) => q s)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) 0 u n p.2) atTop I ∧
      (μ.prod ν).map (fun p : OneSidedRealPath × OneSidedRealPath => (p.1, I p)) =
      (μ.prod ν).map (fun p : OneSidedRealPath × OneSidedRealPath => (p.1,
        p.2 (Real.toNNReal (hyperbolicClock (δ+1/2) (extendOneSidedPath p.1) u)))) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let g (p : OneSidedRealPath × ℝ) :=
    hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) p.2
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
    continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
  have hG : Measurable g := by
    exact (Real.continuous_exp.comp (hEval.sub (continuous_const.mul continuous_snd))).measurable
  have hC : ∀ᵐ p ∂μ, Continuous (fun s => g (p,s)) :=
    Eventually.of_forall fun p => continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _
  exact exists_joint_brownianUniformWeightedIntegral hν hν hG hC le_rfl hu


/-- The law identity also applies to any version of the fixed-time horizontal
Itô integral obtained by convergence in probability of the same left sums
on the product Brownian space. -/
theorem map_hyperbolicHorizontal_eq_brownianClock_of_tendstoInMeasure
    {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    (δ : ℝ) {u : ℝ} (hu : 0 ≤ u)
    {I : OneSidedRealPath × OneSidedRealPath → ℝ}
    (hItô : TendstoInMeasure (μ.prod ν) (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
      brownianUniformWeightedSum (fun s (q : OneSidedRealPath) => q s)
        (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) 0 u n p.2) atTop I) :
    (μ.prod ν).map (fun p : OneSidedRealPath × OneSidedRealPath => (p.1, I p)) =
    (μ.prod ν).map (fun p : OneSidedRealPath × OneSidedRealPath => (p.1,
      p.2 (Real.toNNReal (hyperbolicClock (δ+1/2) (extendOneSidedPath p.1) u)))) := by
  obtain ⟨J, _, _, hProb, hLaw⟩ := exists_hyperbolicHorizontal_brownianClock hμ hν δ hu
  have hEq : I =ᵐ[μ.prod ν] J := tendstoInMeasure_ae_unique hItô hProb
  exact (Measure.map_congr (hEq.mono fun p hp => congrArg (Prod.mk p.1) hp)).trans hLaw

end SineBetaMom

end
