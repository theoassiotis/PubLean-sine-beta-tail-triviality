module

public import SineBetaMom.ReversedCanonicalStochasticMoments

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace SineBetaMom

theorem reversedCanonicalStochasticNoise_norm_pow_memLp_two {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    MemLp (fun ω => ‖noiseIncrement P a b ω‖^m) 2 P.law := by
  have hM := reversedCanonicalStochasticNoise_norm_pow_integrable_and_mean hP hab (m*2)
  apply (memLp_two_iff_integrable_sq
    ((((hP.1 b).sub (hP.1 a)).norm.pow_const m).aestronglyMeasurable)).mpr
  convert hM.1 using 1
  funext ω
  simp only [noiseIncrement,Pi.sub_apply,← pow_mul]

/-- One parabolic cubic cost controls cubic noise, noise-times-width,
and higher-order time errors on every regular compact interval. -/
noncomputable def reversedCanonicalStochasticMeshCost (P : PhaseModel) (a b : ℝ) (n : ℕ)
    (ω : P.Sample) : ℝ :=
  ∑ j ∈ Finset.range n,
    (‖noiseIncrement P (phaseEulerUniformGrid a b n j)
      (phaseEulerUniformGrid a b n (j+1)) ω‖+Real.sqrt ((b-a)/(n : ℝ)))^3

private theorem cube_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ 4*(x^3+y^3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

theorem reversedCanonicalStochasticMeshCost_bound (P : PhaseModel) (a b : ℝ) (n : ℕ)
    (ω : P.Sample) :
    reversedCanonicalStochasticMeshCost P a b n ω ≤
      4*((∑ j ∈ Finset.range n, ‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖^3)+(n : ℝ)*(Real.sqrt ((b-a)/(n : ℝ)))^3) := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, 4*(‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖^3+(Real.sqrt ((b-a)/(n : ℝ)))^3) :=
      Finset.sum_le_sum fun j _ => cube_add_le (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]; simp

theorem memLp_reversedCanonicalStochasticMeshCost {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) : MemLp (reversedCanonicalStochasticMeshCost P a b n) 2 P.law := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0:ℝ)≤0 by rfl)).isProbabilityMeasure
  have hSum := memLp_finsetSum (Finset.range n) (fun j _ =>
    reversedCanonicalStochasticNoise_norm_pow_memLp_two hP
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) 3)
  have hDom := (hSum.add (memLp_const ((n : ℝ)*(Real.sqrt ((b-a)/(n : ℝ)))^3))).const_mul (4:ℝ)
  apply hDom.mono'
  · apply Measurable.aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((((hP.1 _).sub (hP.1 _)).norm.add_const _).pow_const 3)
  · exact Eventually.of_forall fun ω => by
      have hNon : 0 ≤ reversedCanonicalStochasticMeshCost P a b n ω := by
        unfold reversedCanonicalStochasticMeshCost
        exact Finset.sum_nonneg fun j _ => by positivity
      rw [Real.norm_of_nonneg hNon]
      exact reversedCanonicalStochasticMeshCost_bound P a b n ω

/-- The parabolic cubic cost vanishes in mean square. The uniform grids
can have negative or zero endpoints; no positive-time convention is used. -/
theorem tendsto_integral_reversedCanonicalStochasticMeshCost_sq {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ ω, (reversedCanonicalStochasticMeshCost P a b n ω)^2 ∂P.law)
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0:ℝ)≤0 by rfl)).isProbabilityMeasure
  let S (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n,
    ‖noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω‖^3
  let c (n : ℕ) := (n : ℝ)*(Real.sqrt ((b-a)/(n : ℝ)))^3
  have hS (n : ℕ) : MemLp (S n) 2 P.law := memLp_finsetSum _ fun j _ =>
    reversedCanonicalStochasticNoise_norm_pow_memLp_two hP
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) 3
  have hC : Tendsto c atTop (𝓝 0) := by
    have hSq : Tendsto (fun n : ℕ => Real.sqrt ((b-a)/(n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_natCast_atTop_atTop.const_div_atTop (b-a))
    have hL := hSq.const_mul (b-a)
    rw [mul_zero] at hL
    apply hL.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hRt := Real.sq_sqrt (show 0 ≤ (b-a)/(n : ℝ) by positivity)
    dsimp only [c]
    rw [pow_succ, hRt]
    field_simp
  have hUpper : Tendsto (fun n => 32*((∫ ω, (S n ω)^2 ∂P.law)+(c n)^2)) atTop (𝓝 0) := by
    have h := (tendsto_integral_reversedCanonicalStochasticCubicMesh_sq hP hab).add (hC.pow 2)
    simpa only [S,add_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h.const_mul 32
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  have hR := memLp_reversedCanonicalStochasticMeshCost hP hab n
  have hDom : MemLp (fun ω => 4*(S n ω+c n)) 2 P.law :=
    ((hS n).add (memLp_const (c n))).const_mul 4
  calc
    _ ≤ ∫ ω, (4*(S n ω+c n))^2 ∂P.law := by
      apply integral_mono hR.integrable_sq hDom.integrable_sq
      intro ω
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => by positivity)
        (reversedCanonicalStochasticMeshCost_bound P a b n ω) 2
    _ = 16*(∫ ω, (S n ω+c n)^2 ∂P.law) := by simp_rw [mul_pow]; rw [integral_const_mul]; norm_num
    _ ≤ 16*(2*((∫ ω, (S n ω)^2 ∂P.law)+(c n)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using integral_sq_add_le_of_memLp (hS n) (memLp_const (c n))
    _ = _ := by ring

/-- Any measurable aggregate remainder dominated by the parabolic cubic
cost vanishes in L². This is the reusable Taylor-sum deduction after
localization has supplied the deterministic remainder constant. -/
theorem tendsto_integral_reversedCanonicalStochasticRemainder_sq {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (R : ℕ → P.Sample → ℝ) (hR : ∀ n, AEStronglyMeasurable (R n) P.law)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ n, ∀ᵐ ω ∂P.law, |R n ω| ≤ C*reversedCanonicalStochasticMeshCost P a b n ω) :
    Tendsto (fun n : ℕ => ∫ ω, (R n ω)^2 ∂P.law) atTop (𝓝 0) := by
  have hUpper := (tendsto_integral_reversedCanonicalStochasticMeshCost_sq hP hab).const_mul (C^2)
  rw [mul_zero] at hUpper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  have hCost := (memLp_reversedCanonicalStochasticMeshCost hP hab n).const_mul C
  have hRI := hCost.mono' (hR n) ((hBound n).mono fun ω h => by simpa only [Real.norm_eq_abs] using h)
  calc
    _ ≤ ∫ ω, (C*reversedCanonicalStochasticMeshCost P a b n ω)^2 ∂P.law := by
      apply integral_mono_ae hRI.integrable_sq hCost.integrable_sq
      filter_upwards [hBound n] with ω hω
      exact (show (R n ω)^2 = |R n ω|^2 by rw [sq_abs]).le.trans
        (pow_le_pow_left₀ (abs_nonneg _) hω 2)
    _ = _ := by simp_rw [mul_pow]; rw [integral_const_mul]

end SineBetaMom

end
