module

public import SineBetaMom.HyperbolicClockLaplaceODE
public import SineBetaMom.HyperbolicClockLaplaceUniqueness
public import SineBetaMom.HyperbolicEndpointPearson
import SineBetaMom.BrownianGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The finite-time Feynman–Kac test for the Dufresne variance clock. -/
noncomputable def hyperbolicClockLaplaceTest (c rate : ℝ) (t : ℝ≥0) (p : OneSidedRealPath) : ℝ :=
  Real.exp (-(rate * hyperbolicClock c (extendOneSidedPath p) (t : ℝ))) *
    hyperbolicClockLaplace c rate (p t - c * (t : ℝ))

theorem measurable_hyperbolicClock_at (c : ℝ) (t : ℝ≥0) :
    Measurable (fun p : OneSidedRealPath => hyperbolicClock c (extendOneSidedPath p) (t : ℝ)) := by
  simp_rw [hyperbolicClock, intervalIntegral.integral_of_le t.coe_nonneg]
  have hF : Measurable (fun w : OneSidedRealPath × ℝ =>
      hyperbolicHeight c (extendOneSidedPath w.1) w.2 ^ 2) :=
    (Real.continuous_exp.measurable.comp
      (measurable_extendOneSidedPath_joint.sub (measurable_snd.const_mul c))).pow_const 2
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)))).measurable

theorem measurable_hyperbolicClockLaplaceTest {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (t : ℝ≥0) : Measurable (hyperbolicClockLaplaceTest c rate t) := by
  have hF : Continuous (hyperbolicClockLaplace c rate) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hyperbolicClockLaplace hc hr x).continuousAt
  have hEval : Continuous (fun p : OneSidedRealPath => p t) := continuous_eval_const t
  exact (Real.continuous_exp.measurable.comp ((measurable_hyperbolicClock_at c t).const_mul rate).neg).mul
    (hF.measurable.comp (hEval.measurable.sub measurable_const))

theorem hyperbolicClockLaplaceTest_mem_Icc {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (t : ℝ≥0) (p : OneSidedRealPath) : hyperbolicClockLaplaceTest c rate t p ∈ Icc (0 : ℝ) 1 := by
  have hA : Real.exp (-(rate * hyperbolicClock c (extendOneSidedPath p) (t : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
      mul_nonneg hr (hyperbolicClock_nonneg c t t.coe_nonneg)
  have hF := hyperbolicClockLaplace_mem_Icc hc hr (p t - c * (t : ℝ))
  exact ⟨mul_nonneg (Real.exp_pos _).le hF.1,
    (mul_le_mul_of_nonneg_right hA hF.1).trans (by simpa only [one_mul] using hF.2)⟩

/-- The clock test converges to its unweighted terminal transform. This uses
the almost-sure Brownian linear growth bound and the explicit clock tail. -/
theorem ae_tendsto_hyperbolicClockLaplaceTest {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    ∀ᵐ p ∂μ, Tendsto (fun n : ℕ => hyperbolicClockLaplaceTest c rate n p) atTop
      (𝓝 (Real.exp (-(rate * hyperbolicTotalClock c (extendOneSidedPath p))))) := by
  filter_upwards [ae_oneSidedBrownian_sublinear hB] with p hp
  obtain ⟨M,hM⟩ := exists_oneSidedPath_abs_le_add_mul hp (half_pos hc)
  have hExt (u : ℝ) (hu : 0 ≤ u) :
      |extendOneSidedPath p u| ≤ (M : ℝ) + c/2*u := by
    simpa only [extendOneSidedPath, Real.coe_toNNReal u hu] using hM u.toNNReal
  have hUp : ∀ n : ℕ, p n - c * (n : ℝ) ≤ (M : ℝ) + -(c/2)*(n : ℝ) := by
    intro n
    have h := hM (n : ℝ≥0)
    push_cast at h
    linarith [le_abs_self (p n)]
  have hX : Tendsto (fun n : ℕ => p n - c * (n : ℝ)) atTop atBot := by
    have hA := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
      (show -(c/2) < 0 by linarith)
    apply tendsto_atTop_atBot.mpr
    intro a
    obtain ⟨k,hk⟩ := tendsto_atTop_atBot.mp hA (a-M)
    exact ⟨k,fun n hn => (hUp n).trans (by linarith [hk n hn])⟩
  have hTail (n : ℕ) := hyperbolicTotalClock_sub_clock_le (continuous_extendOneSidedPath p)
    (show c/2 < c by linarith) hExt (u := (n : ℝ)) (by positivity)
  have hErr : Tendsto (fun n : ℕ => (Real.exp (2*(M : ℝ))/(2*(c-c/2))) *
      Real.exp (-(2*(c-c/2))*(n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -(2*(c-c/2)) < 0 by linarith))).const_mul
          (Real.exp (2*(M : ℝ))/(2*(c-c/2)))
    simpa using h
  have hDiff : Tendsto (fun n : ℕ => hyperbolicTotalClock c (extendOneSidedPath p) -
      hyperbolicClock c (extendOneSidedPath p) (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hTail n).1) (fun n => (hTail n).2) hErr
  have hC : Tendsto (fun n : ℕ => hyperbolicClock c (extendOneSidedPath p) (n : ℝ))
      atTop (𝓝 (hyperbolicTotalClock c (extendOneSidedPath p))) := by
    have hConst : Tendsto (fun _ : ℕ => hyperbolicTotalClock c (extendOneSidedPath p)) atTop
        (𝓝 (hyperbolicTotalClock c (extendOneSidedPath p))) := tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using hConst.sub hDiff
  have hE := Real.continuous_exp.continuousAt.tendsto.comp (hC.const_mul rate).neg
  have hF := (tendsto_hyperbolicClockLaplace_atBot hc hr).comp hX
  simpa [hyperbolicClockLaplaceTest, Function.comp_def] using hE.mul hF

/-- Constancy of the finite-time test expectations identifies the exact
Dufresne clock law for any positive drift parameter. -/
theorem map_hyperbolicTotalClock_eq_inverseGamma_of_expectation {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {c : ℝ} (hc : 0 < c)
    (hExpectation : ∀ rate : ℝ, 0 ≤ rate → ∀ t : ℝ≥0,
      (∫ p, hyperbolicClockLaplaceTest c rate t p ∂μ) = hyperbolicClockLaplace c rate 0) :
    μ.map (fun p => hyperbolicTotalClock c (extendOneSidedPath p)) =
      (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹) := by
  let := hB.isGaussianProcess.isProbabilityMeasure
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  let T (p : OneSidedRealPath) := hyperbolicTotalClock c (extendOneSidedPath p)
  let R (g : ℝ) := (2*g)⁻¹
  have hT : Measurable T := measurable_hyperbolicTotalClock_path c
  have hR : Measurable R := (measurable_id.const_mul 2).inv
  let : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((gammaMeasure c 1).map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  change μ.map T = (gammaMeasure c 1).map R
  apply measure_eq_of_nonneg_laplace_eq
  · exact (ae_map_iff hT.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
  · exact (ae_map_iff hR.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      ((ae_pos_gammaMeasure_rate_one c).mono fun g hg => inv_nonneg.mpr (mul_nonneg (by norm_num) hg.le))
  · intro rate hr
    have hL : Measurable (fun x : ℝ => Real.exp (-rate*x)) :=
      Real.continuous_exp.measurable.comp (measurable_id.const_mul (-rate))
    rw [integral_map hT.aemeasurable hL.aestronglyMeasurable,
      integral_map hR.aemeasurable hL.aestronglyMeasurable]
    have hLim := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (fun n => (measurable_hyperbolicClockLaplaceTest hc hr (n : ℝ≥0)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun p =>
        (Real.norm_of_nonneg (hyperbolicClockLaplaceTest_mem_Icc hc hr (n : ℝ≥0) p).1).trans_le
          (hyperbolicClockLaplaceTest_mem_Icc hc hr (n : ℝ≥0) p).2)
      (ae_tendsto_hyperbolicClockLaplaceTest hB hc hr)
    simp_rw [hExpectation rate hr] at hLim
    have hConst : Tendsto (fun _ : ℕ => hyperbolicClockLaplace c rate 0) atTop
        (𝓝 (hyperbolicClockLaplace c rate 0)) := tendsto_const_nhds
    calc
      _ = hyperbolicClockLaplace c rate 0 := by
        simpa only [T, neg_mul] using tendsto_nhds_unique hLim hConst
      _ = _ := by
        unfold hyperbolicClockLaplace
        apply integral_congr_ae
        apply Eventually.of_forall
        intro g
        unfold R hyperbolicClockLaplaceKernel hyperbolicClockLaplaceScale
        simp only [mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv, mul_inv_rev, neg_mul]
        congr 1
        ring

end SineBetaMom

end
