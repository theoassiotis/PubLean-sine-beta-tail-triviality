module

public import SineBetaMom.ReversedCanonicalStochasticConvergence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

set_option maxHeartbeats 500000 in
/-- A local parabolic bound for the literal geometric-height remainder. -/
theorem reversedCanonicalStochasticHeightRemainder_parabolic_bound (δ h : ℝ) (w : ℝ × ℝ)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hSmall : |w.2-(δ+1/2)*h| ≤ 1) :
    |reversedCanonicalStochasticHeightRemainder δ h w.2| ≤
      ((1+|δ+1/2|)^3+|δ+1/2|+(δ+1/2)^2/2)*(‖w‖+Real.sqrt h)^3 := by
  let c := δ+1/2
  let s := Real.sqrt h
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr hh₁
  have hs₂ : s^2 = h := Real.sq_sqrt hh
  have hhs : h ≤ s := by nlinarith
  have hn : 0 ≤ ‖w‖ := norm_nonneg _
  have hb : |w.2| ≤ ‖w‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  have hx : |w.2-c*h| ≤ (1+|c|)*(‖w‖+s) := by
    have ht : |w.2-c*h| ≤ |w.2|+|c| * h := by
      simpa only [abs_mul,abs_of_nonneg hh] using abs_sub w.2 (c*h)
    nlinarith [mul_nonneg (abs_nonneg c) hn,mul_le_mul_of_nonneg_left hhs (abs_nonneg c)]
  have hCube : |w.2-c*h|^3 ≤ (1+|c|)^3*(‖w‖+s)^3 := by
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans_eq (mul_pow _ _ _)
  have hMix : |w.2| * h ≤ (‖w‖+s)^3 := by
    have h₁ : s^2 ≤ (‖w‖+s)^2 := pow_le_pow_left₀ hs (by linarith) 2
    have h₂ := mul_le_mul hb h₁ (by positivity : 0 ≤ s^2) (by positivity : 0 ≤ ‖w‖)
    rw [hs₂] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (show ‖w‖ ≤ ‖w‖+s by linarith) (sq_nonneg (‖w‖+s))
    calc
      _ ≤ ‖w‖*(‖w‖+s)^2 := h₂
      _ ≤ (‖w‖+s)*(‖w‖+s)^2 := h₃
      _ = _ := by ring
  have hTime : h^2 ≤ (‖w‖+s)^3 := by
    have h₁ : s^4 ≤ s^3 := by nlinarith [mul_nonneg (pow_nonneg hs 3) (sub_nonneg.mpr hs₁)]
    have h₂ := pow_le_pow_left₀ hs (show s ≤ ‖w‖+s by linarith) 3
    calc
      h^2 = (s^2)^2 := by rw [hs₂]
      _ = s^4 := by ring
      _ ≤ s^3 := h₁
      _ ≤ _ := h₂
  have hRem := reversedCanonicalStochasticHeightRemainder_bound δ h w.2 hSmall
  change _ ≤ |w.2-c*h|^3+|c| * |w.2| * |h|+(c^2/2)*h^2 at hRem
  rw [abs_of_nonneg hh] at hRem
  have hM := mul_le_mul_of_nonneg_left hMix (abs_nonneg c)
  have hT := mul_le_mul_of_nonneg_left hTime (by positivity : 0 ≤ c^2/2)
  change _ ≤ ((1+|c|)^3+|c|+c^2/2)*(‖w‖+s)^3
  rw [mul_assoc |c| |w.2| h] at hRem
  calc
    _ ≤ |w.2-c*h|^3+|c| * (|w.2| * h)+(c^2/2)*h^2 := hRem
    _ ≤ (1+|c|)^3*(‖w‖+s)^3+|c| * (‖w‖+s)^3+(c^2/2)*(‖w‖+s)^3 :=
      add_le_add (add_le_add hCube hM) hT
    _ = _ := by ring

/-- Every continuous driver has uniformly small corrected increments on
all sufficiently fine uniform meshes of a compact interval. -/
theorem eventually_reversedCanonicalStochasticHeight_small {a b c : ℝ} (hab : a ≤ b)
    (W : ℝ → ℝ × ℝ) (hW : ContinuousOn W (Icc a b)) :
    ∀ᶠ n : ℕ in atTop, ∀ j < n,
      |(W (phaseEulerUniformGrid a b n (j+1))-W (phaseEulerUniformGrid a b n j)).2-
        c*((b-a)/(n : ℝ))| ≤ 1 := by
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hW
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp hUC (1/2) (by norm_num)
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hDrift : Tendsto (fun n : ℕ => |c*((b-a)/(n : ℝ))|) atTop (𝓝 0) := by
    simpa only [mul_zero,abs_zero] using (hStep.const_mul c).abs
  filter_upwards [eventually_gt_atTop (0:ℕ),hStep.eventually_lt_const hd,
    hDrift.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hN hC j hj
  have hA := phaseEulerUniformGrid_mem_Icc hab hn hj.le
  have hB := phaseEulerUniformGrid_mem_Icc hab hn (Nat.succ_le_of_lt hj)
  have hDist : dist (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) < d := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j))),phaseEulerUniformGrid_step]
    exact hN
  have hW' := hD _ hA _ hB hDist
  have hCoord : |(W (phaseEulerUniformGrid a b n (j+1))-W (phaseEulerUniformGrid a b n j)).2| < 1/2 := by
    have he : |(W (phaseEulerUniformGrid a b n (j+1))-W (phaseEulerUniformGrid a b n j)).2| ≤
        ‖W (phaseEulerUniformGrid a b n (j+1))-W (phaseEulerUniformGrid a b n j)‖ := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact le_max_right _ _
    rw [dist_comm,dist_eq_norm] at hW'
    exact he.trans_lt hW'
  exact (abs_sub _ _).trans (by linarith)

/-- The sum of absolute geometric-height remainders tends to zero in
probability for the actual Brownian increments. The local exponential guard
is removed using continuous paths, rather than imposed as a new hypothesis. -/
theorem tendstoInMeasure_reversedCanonicalStochasticHeightRemainder_sum
    {P : PhaseModel} (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) (δ : ℝ) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      |reversedCanonicalStochasticHeightRemainder δ ((b-a)/(n : ℝ))
        (noiseIncrement P (phaseEulerUniformGrid a b n j)
          (phaseEulerUniformGrid a b n (j+1)) ω).2|) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0:ℝ)≤0 by rfl)).isProbabilityMeasure
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun ω => ∑ j ∈ Finset.range n,
      |reversedCanonicalStochasticHeightRemainder δ ((b-a)/(n : ℝ))
        (noiseIncrement P (phaseEulerUniformGrid a b n j)
          (phaseEulerUniformGrid a b n (j+1)) ω).2|) P.law := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro j hj
    have hN := ((hP.1 (phaseEulerUniformGrid a b n (j+1))).sub (hP.1 (phaseEulerUniformGrid a b n j))).snd
    have hM : Measurable (fun x : ℝ => |reversedCanonicalStochasticHeightRemainder δ ((b-a)/(n : ℝ)) x|) := by
      unfold reversedCanonicalStochasticHeightRemainder
      fun_prop
    exact hM.comp hN
  apply reversedCanonicalStochastic_inMeasure_of_ae_eventual_bound hMeas
    (tendstoInMeasure_reversedCanonicalStochasticMeshCost hP hab)
  filter_upwards [hP.2.1] with ω hω
  refine ⟨(1+|δ+1/2|)^3+|δ+1/2|+(δ+1/2)^2/2,?_⟩
  have hSmall := eventually_reversedCanonicalStochasticHeight_small hab
    (fun t => P.noise t ω) hω.1.continuousOn (c := δ+1/2)
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [hSmall,hStep.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn hN
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _),
    abs_of_nonneg (show 0 ≤ reversedCanonicalStochasticMeshCost P a b n ω from
      Finset.sum_nonneg fun j _ => by positivity)]
  unfold reversedCanonicalStochasticMeshCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact reversedCanonicalStochasticHeightRemainder_parabolic_bound δ ((b-a)/(n : ℝ)) _
    (by positivity) hN (hn j (Finset.mem_range.mp hj))

end SineBetaMom

end
