module

public import SineBetaMom.BrownianWeightedIntegralMeshMaximal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaMom

/-- The sum of the variances of the Brownian left-point errors over the grid. -/
noncomputable def brownianWeightedMeshVariance {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∫ u in (t i.castSucc : ℝ)..(t i.succ : ℝ), (g (t i.castSucc : ℝ) - g u)^2

theorem brownianWeightedMeshVariance_nonneg {n : ℕ} {t : Fin (n+1) → ℝ≥0}
    (ht : Monotone t) (g : ℝ → ℝ) : 0 ≤ brownianWeightedMeshVariance t g :=
  Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg
    (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))) fun _ _ => sq_nonneg _

/-- A uniform bound on oscillation in each cell bounds the total variance by
its square times the elapsed Brownian time. -/
theorem brownianWeightedMeshVariance_le_of_oscillation {n : ℕ} {t : Fin (n+1) → ℝ≥0}
    (ht : Monotone t) {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ}
    (hOsc : ∀ i : Fin n, ∀ u ∈ Icc (t i.castSucc : ℝ) (t i.succ : ℝ),
      |g (t i.castSucc : ℝ) - g u| ≤ r) :
    brownianWeightedMeshVariance t g ≤ r^2*((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by
  have hCell (i : Fin n) : (∫ u in (t i.castSucc : ℝ)..(t i.succ : ℝ),
      (g (t i.castSucc : ℝ) - g u)^2) ≤ r^2*((t i.succ : ℝ) - (t i.castSucc : ℝ)) := by
    have hI : Continuous (fun u => (g (t i.castSucc : ℝ) - g u)^2) :=
      ((continuous_const (y := g (t i.castSucc : ℝ))).sub hg).pow 2
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i)))
      (hI.intervalIntegrable _ _) (intervalIntegrable_const (c := r^2)) (fun u hu => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hOsc i u hu) 2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r^2)] using h
  have hTel : (∑ i : Fin n, ((t i.succ : ℝ) - (t i.castSucc : ℝ))) =
      (t (Fin.last n) : ℝ) - (t 0 : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hFirst := Fin.sum_univ_succ (fun i : Fin (n+1) => (t i : ℝ))
    have hLast := Fin.sum_univ_castSucc (fun i : Fin (n+1) => (t i : ℝ))
    linarith
  calc
    brownianWeightedMeshVariance t g ≤
        ∑ i : Fin n, r^2*((t i.succ : ℝ) - (t i.castSucc : ℝ)) :=
      Finset.sum_le_sum fun i _ => hCell i
    _ = r^2*((t (Fin.last n) : ℝ) - (t 0 : ℝ)) := by rw [← Finset.mul_sum, hTel]

/-- On a fixed compact time interval the sum of the left-point error variances
vanishes for every varying deterministic grid whose largest cell width goes to zero. -/
theorem tendsto_brownianWeightedMeshVariance {g : ℝ → ℝ} (hg : Continuous g)
    {N : ℕ → ℕ} (t : ∀ n, Fin (N n+1) → ℝ≥0) (ht : ∀ n, Monotone (t n))
    {T : ℝ≥0} (hT : ∀ n, t n (Fin.last (N n)) ≤ T)
    {mesh : ℕ → ℝ} (hWidth : ∀ n (i : Fin (N n)),
      (t n i.succ : ℝ) - (t n i.castSucc : ℝ) ≤ mesh n)
    (hMesh : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun n => brownianWeightedMeshVariance (t n) g) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := Real.sqrt (ε / (1+(T:ℝ)))
  have hDen : 0 < 1+(T:ℝ) := by positivity
  have hr : 0 < r := Real.sqrt_pos_of_pos (div_pos hε hDen)
  have hrSq : r^2 = ε / (1+(T:ℝ)) := Real.sq_sqrt (div_nonneg hε.le hDen.le)
  have hSmall : r^2*(T:ℝ) < ε := by
    rw [hrSq, div_mul_eq_mul_div, div_lt_iff₀ hDen]
    nlinarith
  have hUC : UniformContinuousOn g (Icc (0:ℝ) (T:ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨d, hd, hD⟩ := Metric.uniformContinuousOn_iff.mp hUC r hr
  filter_upwards [hMesh.eventually_lt_const hd] with n hn
  have hBox (j : Fin (N n+1)) : (t n j : ℝ) ∈ Icc (0:ℝ) (T:ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr ((ht n (Fin.le_last j)).trans (hT n))⟩
  have hOsc (i : Fin (N n)) (u : ℝ) (hu : u ∈ Icc (t n i.castSucc : ℝ) (t n i.succ : ℝ)) :
      |g (t n i.castSucc : ℝ) - g u| ≤ r := by
    have hIn : u ∈ Icc (0:ℝ) (T:ℝ) :=
      ⟨(hBox i.castSucc).1.trans hu.1, hu.2.trans (hBox i.succ).2⟩
    have hDist : dist (t n i.castSucc : ℝ) u < d := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact (sub_le_sub_right hu.2 _).trans_lt ((hWidth n i).trans_lt hn)
    rw [← Real.dist_eq]
    exact (hD _ (hBox i.castSucc) _ hIn hDist).le
  have hEnd : (t n (Fin.last (N n)) : ℝ) - (t n 0 : ℝ) ≤ (T:ℝ) :=
    (sub_le_self _ (NNReal.coe_nonneg _)).trans (NNReal.coe_le_coe.mpr (hT n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (brownianWeightedMeshVariance_nonneg (ht n) g)]
  exact (brownianWeightedMeshVariance_le_of_oscillation (ht n) hg hOsc).trans_lt
    ((mul_le_mul_of_nonneg_left hEnd (sq_nonneg r)).trans_lt hSmall)

/-- The maximum over all grid endpoints converges to zero in probability for
any varying deterministic grids of vanishing mesh on a common compact time
interval. The horizontal process may be any measurable continuous version
satisfying the prescribed interval left-sum limits. -/
theorem tendstoInMeasure_brownianWeightedMeshError {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {X : D × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
      (fun m (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) m p.2)
      atTop (fun p => X p b - X p a))
    {N : ℕ → ℕ} (t : ∀ n, Fin (N n+1) → ℝ≥0) (ht : ∀ n, Monotone (t n))
    {T : ℝ≥0} (hT : ∀ n, t n (Fin.last (N n)) ≤ T)
    {mesh : ℕ → ℝ} (hWidth : ∀ n (i : Fin (N n)),
      (t n i.succ : ℝ) - (t n i.castSucc : ℝ) ≤ mesh n)
    (hMesh : Tendsto mesh atTop (𝓝 0)) :
    TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
      brownianWeightedMeshError (t n) (fun u => g (p.1,u)) p.2 (X p)) atTop 0 := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let E (n : ℕ) (p : D × OneSidedRealPath) :=
    brownianWeightedMeshError (t n) (fun u => g (p.1,u)) p.2 (X p)
  have hM (n : ℕ) : Measurable (E n) := measurable_brownianWeightedMeshError hG hX (t n)
  have hTail (n : ℕ) := ae_brownianWeightedMeshError_maximal hμ hG hC (t n) (ht n)
    (fun i => hI _ _ (ht n (Fin.castSucc_le_succ i)))
  apply tendstoInMeasure_prod_of_section_tendstoInMeasure hM measurable_const
  filter_upwards [hC, ae_all_iff.mpr hTail] with d hd hBounds
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hVariance := tendsto_brownianWeightedMeshVariance hd t ht hT hWidth hMesh
  have hUpper : Tendsto (fun n => ENNReal.ofReal
      (brownianWeightedMeshVariance (t n) (fun u => g (d,u)) / ε^2)) atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hVariance.div_const (ε^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  have hEq : {w : OneSidedRealPath | ε ≤ dist (E n (d,w)) (0 : ℝ)} =
      {w | ε ≤ E n (d,w)} := by
    ext w
    rw [mem_ofPred_eq, mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (brownianWeightedMeshError_nonneg _ _ _ _)]
  change μ {w | ε ≤ dist (E n (d,w)) (0:ℝ)} ≤ _
  rw [hEq]
  exact hBounds n ε hε

/-- The same endpoint estimate with the actual process value, for grids
anchored at zero and an integral that starts almost surely at zero. -/
theorem tendstoInMeasure_brownianWeightedMeshError_of_zero {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {X : D × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hX0 : ∀ᵐ p ∂η.prod μ, X p 0 = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
      (fun m (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) m p.2)
      atTop (fun p => X p b - X p a))
    {N : ℕ → ℕ} (t : ∀ n, Fin (N n+1) → ℝ≥0) (ht : ∀ n, Monotone (t n))
    (ht0 : ∀ n, t n 0 = 0) {T : ℝ≥0} (hT : ∀ n, t n (Fin.last (N n)) ≤ T)
    {mesh : ℕ → ℝ} (hWidth : ∀ n (i : Fin (N n)),
      (t n i.succ : ℝ) - (t n i.castSucc : ℝ) ≤ mesh n)
    (hMesh : Tendsto mesh atTop (𝓝 0)) :
    TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
      (Finset.univ : Finset (Fin (N n+1))).sup' Finset.univ_nonempty (fun j =>
        |brownianWeightedMeshSum (t n) (fun u => g (p.1,u)) p.2 j - X p (t n j)|))
      atTop 0 := by
  apply TendstoInMeasure.congr_left _
    (tendstoInMeasure_brownianWeightedMeshError hμ hG hC hX hI t ht hT hWidth hMesh)
  intro n
  filter_upwards [hX0] with p hp
  simp only [brownianWeightedMeshError, ht0 n, hp, sub_zero]

end SineBetaMom

end
