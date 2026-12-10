module

public import SineBetaMom.HyperbolicWeightedStepExistence
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

/-- The normalized horizontal sum with weights evaluated at the right
endpoints. This convention arises upon reversing the original left sums. -/
noncomputable def hyperbolicNormalizedRightSum (P : PhaseModel) (c a b : ℝ) (n : ℕ)
    (ω : P.Sample) : ℝ :=
  let t := phaseEulerUniformGrid a b n
  ∑ j ∈ Finset.range n,
    hyperbolicRelativeWeight P c a (t (j+1)) ω * (noiseIncrement P (t j) (t (j+1)) ω).1

private theorem tendstoInMeasure_of_gaussianVariance_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}
    (hLaw : ∀ n, HasLaw (f n) (gaussianReal 0 (v n)) μ)
    (hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have he : ENNReal.ofReal (ε^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hLim : Tendsto (fun n => ENNReal.ofReal (v n : ℝ) / ENNReal.ofReal (ε^2))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hv
    rw [ENNReal.ofReal_zero] at h
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h (Or.inr he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => zero_le) ?_
  intro n
  simp only [sub_zero]
  have hSq : Integrable (fun ω => (f n ω)^2) μ :=
    (memLp_two_iff_integrable_sq (hLaw n).aemeasurable.aestronglyMeasurable).mp
      ((hLaw n).memLp (memLp_id_gaussianReal 2))
  have hVar : (∫ ω, (f n ω)^2 ∂μ) = (v n : ℝ) := by
    rw [← variance_of_integral_eq_zero (hLaw n).aemeasurable
      ((hLaw n).integral_eq.trans integral_id_gaussianReal), (hLaw n).variance_eq,
      variance_id_gaussianReal]
  have hMarkov := meas_ge_le_lintegral_div (μ := μ) hSq.aemeasurable.ennreal_ofReal he
    ENNReal.ofReal_ne_top
  have hInt : (∫⁻ ω, ENNReal.ofReal ((f n ω)^2) ∂μ) = ENNReal.ofReal (v n : ℝ) :=
    (ofReal_integral_eq_lintegral_ofReal hSq (Eventually.of_forall fun ω => sq_nonneg (f n ω))).symm.trans
      (congrArg ENNReal.ofReal hVar)
  rw [hInt] at hMarkov
  refine (measure_mono (t := {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n ω)^2)}) ?_).trans hMarkov
  intro ω hω
  apply ENNReal.ofReal_le_ofReal
  change ε ≤ ‖f n ω‖ at hω
  rw [Real.norm_eq_abs] at hω
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le hω 2

private theorem tendsto_weightedRightLeftVariance {g : ℝ → ℝ} (hg : Continuous g)
    {T : ℝ} (hT : 0 ≤ T) :
    let u := phaseEulerUniformGrid 0 T
    let t (n : ℕ) (i : Fin (n+1)) := (u n i.val).toNNReal
    let d (n : ℕ) (i : Fin n) := g (u n (i.val+1))-g (u n i.val)
    Tendsto (fun n => (brownianWeightedVariance (t n) (d n) : ℝ)) atTop (𝓝 0) := by
  dsimp only
  let u := phaseEulerUniformGrid 0 T
  let t (n : ℕ) (i : Fin (n+1)) := (u n i.val).toNNReal
  let d (n : ℕ) (i : Fin n) := g (u n (i.val+1))-g (u n i.val)
  change Tendsto (fun n => (brownianWeightedVariance (t n) (d n) : ℝ)) atTop (𝓝 0)
  have ht (n : ℕ) : Monotone (t n) := fun i j hij =>
    Real.toNNReal_mono (monotone_phaseEulerUniformGrid hT n (Fin.le_iff_val_le_val.mp hij))
  have hu (n j : ℕ) : 0 ≤ u n j := by
    simpa only [u,phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid hT n (Nat.zero_le j)
  have hStep (n : ℕ) (i : Fin n) : (t n i.succ : ℝ)-(t n i.castSucc : ℝ) = T/(n:ℝ) := by
    simp only [t, Fin.val_succ, Fin.val_castSucc, Real.coe_toNNReal _ (hu _ _), u,
      phaseEulerUniformGrid_step, sub_zero]
  have hMesh : Tendsto (fun n : ℕ => T/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := Real.sqrt (ε/(T+1))
  have hr : 0 < r := Real.sqrt_pos_of_pos (div_pos hε (by linarith))
  have hrSq : r^2 = ε/(T+1) := Real.sq_sqrt (div_nonneg hε.le (by linarith))
  have hSmall : r^2*T < ε := by
    rw [hrSq,div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < T+1)]
    nlinarith
  have hUC : UniformContinuousOn g (Icc (0:ℝ) T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hδg⟩ := Metric.uniformContinuousOn_iff.mp hUC r hr
  filter_upwards [hMesh.eventually_lt_const hδ,eventually_gt_atTop 0] with n hnδ hn
  have hd (i : Fin n) : |d n i| ≤ r := by
    have hdist : dist (u n (i.val+1)) (u n i.val) < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
        (monotone_phaseEulerUniformGrid hT n (Nat.le_succ i.val)))]
      simpa only [u,phaseEulerUniformGrid_step,sub_zero] using hnδ
    change |g (u n (i.val+1))-g (u n i.val)| ≤ r
    rw [← Real.dist_eq]
    exact (hδg _ (phaseEulerUniformGrid_mem_Icc hT hn (Nat.succ_le_of_lt i.isLt))
      _ (phaseEulerUniformGrid_mem_Icc hT hn i.isLt.le) hdist).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _),coe_brownianWeightedVariance (ht n)]
  simp_rw [hStep]
  calc
    _ ≤ ∑ _ : Fin n, r^2*(T/(n:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_right h (div_nonneg hT (Nat.cast_nonneg n))
    _ = r^2*T := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    _ < ε := hSmall

/-- On each ordered finite interval, normalized right and left horizontal
sums have the same probability limit for the two independent driver
coordinates, even when the interval intersects the time origin. -/
theorem tendstoInMeasure_hyperbolicNormalizedRightSum_sub_leftSum_zero
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P.law (fun n ω => hyperbolicNormalizedRightSum P c a b n ω -
      hyperbolicNormalizedLeftSum P c a b n ω) atTop (fun _ => 0) := by
  obtain ⟨μ,hProb,hμ⟩ := exists_oneSidedBrownianPathLaw
  let : IsProbabilityMeasure μ := hProb
  obtain ⟨D,hD,hDEq⟩ := exists_hyperbolicForwardBrownianPair hNoise hμ a
  let T := b-a
  have hT : 0 ≤ T := sub_nonneg.mpr hab
  let u := phaseEulerUniformGrid 0 T
  let t (n : ℕ) (i : Fin (n+1)) := (u n i.val).toNNReal
  let g (B : OneSidedRealPath) (v : ℝ) := Real.exp (B v.toNNReal-c*v)
  let d (B : OneSidedRealPath) (n : ℕ) (i : Fin n) := g B (u n (i.val+1))-g B (u n i.val)
  let S (n : ℕ) (p : OneSidedRealPath × OneSidedRealPath) :=
    brownianWeightedSum (fun v (W : OneSidedRealPath) => W v) (t n) (d p.1 n) p.2
  have hM (n : ℕ) : Measurable (S n) := by
    have hv (r : ℝ) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => g p.1 r) :=
      Real.continuous_exp.measurable.comp
        (((ContinuousMap.measurable_eval r.toNNReal).comp measurable_fst).sub_const _)
    have hw (v : ℝ≥0) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.2 v) :=
      (ContinuousMap.measurable_eval v).comp measurable_snd
    exact Finset.measurable_sum _ fun i _ => ((hv _).sub (hv _)).mul ((hw _).sub (hw _))
  have hS : TendstoInMeasure (μ.prod μ) S atTop (fun _ => 0) := by
    apply tendstoInMeasure_prod_of_section_tendstoInMeasure hM measurable_const
    refine Eventually.of_forall fun B => ?_
    have hC : Continuous (g B) := Real.continuous_exp.comp
      ((B.continuous.comp continuous_real_toNNReal).sub (continuous_id.const_mul c))
    have ht (n : ℕ) : Monotone (t n) := fun i j hij =>
      Real.toNNReal_mono (monotone_phaseEulerUniformGrid hT n (Fin.le_iff_val_le_val.mp hij))
    exact tendstoInMeasure_of_gaussianVariance_zero
      (fun n => hasLaw_brownianWeightedSum hμ (ht n) (d B n))
      (tendsto_weightedRightLeftVariance hC hT)
  refine (tendstoInMeasure_measurePreserving_pullback hD hS).congr_left fun n => ?_
  filter_upwards [hDEq] with ω hω
  let p := D ω
  let τ := phaseEulerUniformGrid a b
  have hu (j : ℕ) : 0 ≤ u n j := by
    simpa only [u,phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid hT n (Nat.zero_le j)
  have hShift (j : ℕ) : a+u n j = τ n j := by
    simp only [u,τ,T,phaseEulerUniformGrid,zero_add,sub_zero]
  have hpV (j : ℕ) : p.1 (u n j).toNNReal = (noiseIncrement P a (τ n j) ω).2 := by
    have h := congrArg Prod.snd (hω (u n j).toNNReal)
    rwa [Real.coe_toNNReal _ (hu j),hShift] at h
  have hpH (j : ℕ) : p.2 (u n j).toNNReal = (noiseIncrement P a (τ n j) ω).1 := by
    have h := congrArg Prod.fst (hω (u n j).toNNReal)
    rwa [Real.coe_toNNReal _ (hu j),hShift] at h
  have hY (j : ℕ) : g p.1 (u n j) = hyperbolicRelativeWeight P c a (τ n j) ω := by
    unfold g hyperbolicRelativeWeight
    rw [hpV,← hShift,add_sub_cancel_left]
  have hW (j : ℕ) : p.2 (u n (j+1)).toNNReal-p.2 (u n j).toNNReal =
      (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 := by
    rw [hpH,hpH]
    change (P.noise (τ n (j+1)) ω).1-(P.noise a ω).1 -
      ((P.noise (τ n j) ω).1-(P.noise a ω).1) =
      (P.noise (τ n (j+1)) ω).1-(P.noise (τ n j) ω).1
    ring
  change (∑ i : Fin n, d p.1 n i * (p.2 (t n i.succ)-p.2 (t n i.castSucc))) = _
  change (∑ i : Fin n, (g p.1 (u n (i.val+1))-g p.1 (u n i.val)) *
      (p.2 (u n (i.val+1)).toNNReal-p.2 (u n i.val).toNNReal)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => (g p.1 (u n (j+1))-g p.1 (u n j)) *
    (p.2 (u n (j+1)).toNNReal-p.2 (u n j).toNNReal))]
  simp only [hyperbolicNormalizedRightSum,hyperbolicNormalizedLeftSum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hY,hY,hW,sub_mul]

/-- A normalized right-atom limit agrees with the left-atom limit on the
same deterministic interval. -/
theorem tendstoInMeasure_hyperbolicNormalizedLeftSum_of_right
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {c a b : ℝ} (hab : a ≤ b) {J : P.Sample → ℝ}
    (hJ : TendstoInMeasure P.law (hyperbolicNormalizedRightSum P c a b) atTop J) :
    TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c a b) atTop J := by
  have hR : TendstoInMeasure P.law (fun n ω => hyperbolicNormalizedRightSum P c a b n ω - J ω)
      atTop (fun _ => 0) := by
    simpa only [tendstoInMeasure_iff_norm,sub_zero] using hJ
  have hRL := tendstoInMeasure_hyperbolicNormalizedRightSum_sub_leftSum_zero hNoise c hab
  have hLR : TendstoInMeasure P.law
      (fun n ω => hyperbolicNormalizedLeftSum P c a b n ω-hyperbolicNormalizedRightSum P c a b n ω)
      atTop (fun _ => 0) := by
    simpa only [tendstoInMeasure_iff_norm,sub_zero,norm_sub_rev] using hRL
  have hL := tendstoInMeasure_zero_add_real hLR hR
  simpa only [tendstoInMeasure_iff_norm,sub_zero,sub_add_sub_cancel] using hL

/-- The right-atom contract can be substituted for the left-atom contract
when transporting a normalized horizontal Brownian integral by time reversal. -/
theorem hyperbolicNormalizedLeftLimit_of_rightLimits
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {c : ℝ} {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : ∀ a b, a ≤ b → TendstoInMeasure P.law (hyperbolicNormalizedRightSum P c a b) atTop (J a b)) :
    HyperbolicNormalizedLeftLimit P c J :=
  fun a b hab => tendstoInMeasure_hyperbolicNormalizedLeftSum_of_right hNoise hab (hJ a b hab)

/-- Right sums specified only before a terminal time determine a left-sum
family on that half-line. The family is extended using the Brownian
horizontal integral on the remaining intervals. -/
theorem exists_hyperbolicNormalizedLeftLimit_agree_right_before
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {c T : ℝ} {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : ∀ a b, a ≤ b → b ≤ T →
      TendstoInMeasure P.law (hyperbolicNormalizedRightSum P c a b) atTop (J a b)) :
    ∃ K : ℝ → ℝ → P.Sample → ℝ, HyperbolicNormalizedLeftLimit P c K ∧
      ∀ a b, b ≤ T → K a b = J a b := by
  obtain ⟨L,hL,_⟩ := exists_hyperbolicNormalizedLeftLimit hNoise c
  refine ⟨fun a b => if b ≤ T then J a b else L a b,?_,?_⟩
  · intro a b hab
    by_cases hb : b ≤ T
    · simpa only [ite_eq_left hb] using
        tendstoInMeasure_hyperbolicNormalizedLeftSum_of_right hNoise hab (hJ a b hab hb)
    · simpa only [ite_eq_right hb] using hL a b hab
  · intro a b hb
    exact ite_eq_left hb

end SineBetaMom

end
