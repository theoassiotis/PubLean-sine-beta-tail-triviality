module

public import SineBetaMom.HyperbolicClockLaplaceBrownianGrid
public import SineBetaMom.HyperbolicClockLaplaceLaw
public import SineBetaMom.CJTerminalPhase
import SineBetaMom.PhaseEulerRiemann
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private noncomputable def clockLaplaceMeshTest (c rate : ℝ) (T : ℝ≥0) (n : ℕ)
    (p : OneSidedRealPath) : ℝ :=
  Real.exp (-(rate * phaseEulerRiemannSum 0 T n
    (fun t => hyperbolicHeight c (extendOneSidedPath p) t ^ 2))) *
      hyperbolicClockLaplace c rate (p T - c * (T : ℝ))

private theorem measurable_clockLaplaceMeshTest {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (T : ℝ≥0) (n : ℕ) : Measurable (clockLaplaceMeshTest c rate T n) := by
  have hTerm (t : ℝ) : Measurable (fun p : OneSidedRealPath =>
      hyperbolicHeight c (extendOneSidedPath p) t ^ 2) := by
    apply Measurable.pow_const _ (2 : ℕ)
    unfold hyperbolicHeight
    exact Real.continuous_exp.measurable.comp
      ((measurable_extendOneSidedPath_joint.comp (measurable_id.prodMk measurable_const)).sub
        measurable_const)
  have hSum : Measurable (fun p : OneSidedRealPath => phaseEulerRiemannSum 0 T n
      (fun t => hyperbolicHeight c (extendOneSidedPath p) t ^ 2)) := by
    unfold phaseEulerRiemannSum
    exact Finset.measurable_sum _ fun j _ => (hTerm _).const_mul _
  exact (Real.continuous_exp.measurable.comp (hSum.const_mul rate).neg).mul
    ((contDiff_hyperbolicClockLaplace hc hr).continuous.measurable.comp
      ((continuous_eval_const T).measurable.sub measurable_const))

private theorem clockLaplaceMeshTest_mem_Icc {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (T : ℝ≥0) (n : ℕ) (p : OneSidedRealPath) : clockLaplaceMeshTest c rate T n p ∈ Icc (0 : ℝ) 1 := by
  let S := phaseEulerRiemannSum 0 T n (fun t => hyperbolicHeight c (extendOneSidedPath p) t ^ 2)
  have hS : 0 ≤ S := by
    unfold S phaseEulerRiemannSum
    simp only [phaseEulerUniformGrid_step, sub_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg T.coe_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
  let A := Real.exp (-(rate*S))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hS))
  have hf := hyperbolicClockLaplace_mem_Icc hc hr (p T - c * (T : ℝ))
  exact ⟨mul_nonneg hA hf.1, (mul_le_mul_of_nonneg_right hA1 hf.1).trans
    (by simpa only [one_mul] using hf.2)⟩

private theorem tendsto_clockLaplaceMeshTest (c rate : ℝ) (T : ℝ≥0) (p : OneSidedRealPath) :
    Tendsto (fun n => clockLaplaceMeshTest c rate T n p) atTop
      (𝓝 (hyperbolicClockLaplaceTest c rate T p)) := by
  let f (t : ℝ) := hyperbolicHeight c (extendOneSidedPath p) t ^ 2
  have hf : Continuous f := (continuous_hyperbolicHeight (continuous_extendOneSidedPath p) c).pow 2
  have hSum := tendsto_phaseEulerRiemannSum T.coe_nonneg hf.continuousOn
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le T.coe_nonneg] at hSum
  have hA := Real.continuous_exp.continuousAt.tendsto.comp (hSum.const_mul rate).neg
  simpa [clockLaplaceMeshTest, hyperbolicClockLaplaceTest, hyperbolicClock, f, Function.comp_def] using
    hA.mul_const (hyperbolicClockLaplace c rate (p T - c * (T : ℝ)))

private theorem clockLaplaceMeshTest_eq_gaussianWalk {T : ℝ≥0} (hT : 0 < T) (c rate : ℝ)
    {n : ℕ} (hn : 0 < n) (p : OneSidedRealPath) (hp : p 0 = 0) :
    clockLaplaceMeshTest c rate T n p =
      hyperbolicClockGaussianWalkTest c rate (T / (n : ℝ≥0)) n 0
        (hyperbolicClockGridGaussianRow (T / (n : ℝ≥0)) 0 n p) := by
  let h : ℝ≥0 := T/(n : ℝ≥0)
  have hnR : (0 : ℝ≥0) < (n : ℝ≥0) := Nat.cast_pos.mpr hn
  have hh : 0 < h := div_pos hT hnR
  have hGrid (j : ℕ) : phaseEulerUniformGrid 0 T n j = (hyperbolicClockGridTime h j : ℝ) := by
    simp [phaseEulerUniformGrid, hyperbolicClockGridTime, h]
  have hZero : hyperbolicClockGridLogHeight c h p 0 = 0 := by
    simp [hyperbolicClockGridLogHeight, hyperbolicClockGridTime, hp]
  have hLast : hyperbolicClockGridTime h n = T := by
    unfold hyperbolicClockGridTime h
    exact mul_div_cancel₀ T hnR.ne'
  have hHeight (j : ℕ) :
      hyperbolicHeight c (extendOneSidedPath p) (phaseEulerUniformGrid 0 T n j)^2 =
        Real.exp (2*hyperbolicClockGridLogHeight c h p j) := by
    rw [hGrid]
    unfold hyperbolicHeight extendOneSidedPath hyperbolicClockGridLogHeight
    rw [Real.toNNReal_coe, ← Real.exp_nat_mul]
    norm_num
  change clockLaplaceMeshTest c rate T n p = hyperbolicClockGaussianWalkTest c rate (h : ℝ) n 0
    (hyperbolicClockGridGaussianRow h 0 n p)
  rw [← hZero, hyperbolicClockGaussianWalkTest_eq_sampled hh]
  simp only [Nat.zero_add]
  unfold clockLaplaceMeshTest phaseEulerRiemannSum
  simp_rw [phaseEulerUniformGrid_step, sub_zero, hHeight]
  rw [show (T : ℝ)/(n : ℝ) = (h : ℝ) from rfl, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_left_comm rate (h : ℝ), hyperbolicClockGridLogHeight, hLast]

/-- The killed log-height test has constant expectation at each finite time.
The proof uses exact independent Gaussian rows and deterministic left sums. -/
theorem integral_hyperbolicClockLaplaceTest_eq {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (T : ℝ≥0) :
    (∫ p, hyperbolicClockLaplaceTest c rate T p ∂μ) = hyperbolicClockLaplace c rate 0 := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ T from bot_le) with rfl | hT
  · have hEq : hyperbolicClockLaplaceTest c rate 0 =ᵐ[μ] fun _ => hyperbolicClockLaplace c rate 0 :=
      hB.eval_zero_ae_eq_zero.mono fun p hp => by simp [hyperbolicClockLaplaceTest, hyperbolicClock, hp]
    rw [integral_congr_ae hEq]
    simp
  let I (n : ℕ) := ∫ p, clockLaplaceMeshTest c rate T (n+1) p ∂μ
  have hLim : Tendsto I atTop (𝓝 (∫ p, hyperbolicClockLaplaceTest c rate T p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (measurable_clockLaplaceMeshTest hc hr T (n+1)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun p =>
        (Real.norm_of_nonneg (clockLaplaceMeshTest_mem_Icc hc hr T (n+1) p).1).trans_le
          (clockLaplaceMeshTest_mem_Icc hc hr T (n+1) p).2
    · exact Eventually.of_forall fun p => (tendsto_clockLaplaceMeshTest c rate T p).comp
        (tendsto_add_atTop_nat 1)
  let h (n : ℕ) : ℝ≥0 := T/((n+1 : ℕ) : ℝ≥0)
  have hh (n : ℕ) : 0 < h n := div_pos hT (by positivity)
  have hEq (n : ℕ) : I n = hyperbolicClockGaussianWalkExpectation c rate (h n : ℝ) (n+1) 0 := by
    have hF : Measurable (fun z : Fin (n+1) → ℝ =>
        hyperbolicClockGaussianWalkTest c rate (h n : ℝ) (n+1) 0 z) :=
      (continuous_hyperbolicClockGaussianWalkTest hc hr (h n : ℝ) (n+1)).measurable.comp
        (measurable_const.prodMk measurable_id)
    change (∫ p, clockLaplaceMeshTest c rate T (n+1) p ∂μ) = _
    calc
      _ = ∫ p, hyperbolicClockGaussianWalkTest c rate (h n : ℝ) (n+1) 0
          (hyperbolicClockGridGaussianRow (h n) 0 (n+1) p) ∂μ := by
        apply integral_congr_ae
        exact hB.eval_zero_ae_eq_zero.mono fun p hp =>
          clockLaplaceMeshTest_eq_gaussianWalk hT c rate (Nat.succ_pos n) p hp
      _ = _ := (hasLaw_hyperbolicClockGridGaussianRow hB (hh n) 0 (n+1)).integral_comp hF.aestronglyMeasurable
  have hSmall : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [h, div_eq_mul_inv] using hs.const_mul (T : ℝ)
  have hh1 : ∀ᶠ n in atTop, (h n : ℝ) ≤ 1 := (hSmall.eventually_lt_const zero_lt_one).mono fun _ => le_of_lt
  have hLocal : ∀ᶠ n in atTop, |I n - hyperbolicClockLaplace c rate 0| ≤
      (hyperbolicClockGaussianStepBound c * (T : ℝ)) * Real.sqrt (h n : ℝ) := by
    filter_upwards [hh1] with n hn
    rw [hEq]
    have hErr := abs_hyperbolicClockGaussianWalkExpectation_sub_le hc hr (h n).coe_nonneg hn (n+1) 0
    refine hErr.trans_eq ?_
    have hMass : (((n+1 : ℕ) : ℝ) * (h n : ℝ)) = (T : ℝ) := by
      change ((n+1 : ℕ) : ℝ) * ((T : ℝ)/((n+1 : ℕ) : ℝ)) = (T : ℝ)
      rw [mul_div_cancel₀ _ (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)]
    rw [← hMass]
    ring
  have hErrToZero : Tendsto (fun n => |I n - hyperbolicClockLaplace c rate 0|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hLocal
    simpa using hSmall.sqrt.const_mul (hyperbolicClockGaussianStepBound c * (T : ℝ))
  have hLim' : Tendsto I atTop (𝓝 (hyperbolicClockLaplace c rate 0)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hErrToZero)
  exact tendsto_nhds_unique hLim hLim'

/-- Dufresne's inverse-gamma law for the variance clock of geometric
Brownian motion with negative log-drift (-c). -/
theorem map_hyperbolicTotalClock_eq_inverseGamma {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {c : ℝ} (hc : 0 < c) :
    μ.map (fun p => hyperbolicTotalClock c (extendOneSidedPath p)) =
      (gammaMeasure c 1).map (fun g : ℝ => (2*g)⁻¹) :=
  map_hyperbolicTotalClock_eq_inverseGamma_of_expectation hB hc
    (fun _ hr T => integral_hyperbolicClockLaplaceTest_eq hB hc hr T)

/-- Li–Valkó Theorem 11, specialized to real tilt, with the explicit
time-changed Brownian endpoint on the canonical independent driver pair. -/
theorem hasLaw_hyperbolicBrownianEndpoint_realTilt {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ) :
    HasLaw (fun p : OneSidedRealPath × OneSidedRealPath => (hyperbolicBrownianDiracPath β δ p).endpoint)
      (cjPearsonLaw (δ+1)) (μB.prod μW) :=
  hasLaw_hyperbolicBrownianEndpoint_of_inverseGamma hW β hδ
    (map_hyperbolicTotalClock_eq_inverseGamma hB (by linarith))

/-- The real-tilt Brownian endpoint gives the exact terminal angle law on
the branch `[0,2π)` used in the phase equation. -/
theorem hasLaw_hyperbolicBrownianTerminalPhase_realTilt {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ) :
    HasLaw (fun p : OneSidedRealPath × OneSidedRealPath =>
      cjTerminalPhase (hyperbolicBrownianDiracPath β δ p).endpoint) (terminalLaw δ) (μB.prod μW) := by
  have hEnd : MeasurePreserving
      (fun p : OneSidedRealPath × OneSidedRealPath => (hyperbolicBrownianDiracPath β δ p).endpoint)
      (μB.prod μW) (cjPearsonLaw (δ+1)) :=
    ⟨(measurable_hyperbolicBrownianDiracPath β δ).2.2,
      (hasLaw_hyperbolicBrownianEndpoint_realTilt hB hW β hδ).map_eq⟩
  exact ((measurePreserving_cjTerminalPhase δ).comp hEnd).hasLaw

end SineBetaMom

end
