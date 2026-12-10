module

public import SineBetaMom.BrownianWeightedIntegralLimit
public import SineBetaMom.PhaseEulerUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- Left-point weighted Brownian sum on the uniform grid of an interval. -/
noncomputable def brownianUniformWeightedSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Ω → ℝ :=
  brownianWeightedSum B (fun i : Fin (n+1) => (phaseEulerUniformGrid a b n i.val).toNNReal)
    (fun i => g (phaseEulerUniformGrid a b n i.val))

theorem brownianUniformWeightedSum_eq_sum_range {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) (ω : Ω) :
    brownianUniformWeightedSum B g a b n ω =
      ∑ i ∈ Finset.range n, g (phaseEulerUniformGrid a b n i) *
        (B (phaseEulerUniformGrid a b n (i+1)).toNNReal ω -
         B (phaseEulerUniformGrid a b n i).toNNReal ω) := by
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => g (phaseEulerUniformGrid a b n i) *
    (B (phaseEulerUniformGrid a b n (i+1)).toNNReal ω -
     B (phaseEulerUniformGrid a b n i).toNNReal ω)) n

/-- Discrete variance clock on the same uniform partition. -/
noncomputable def brownianUniformWeightedVariance (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ≥0 :=
  brownianWeightedVariance (fun i : Fin (n+1) => (phaseEulerUniformGrid a b n i.val).toNNReal)
    (fun i => g (phaseEulerUniformGrid a b n i.val))

theorem hasLaw_brownianUniformWeightedSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (g : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (n : ℕ) :
    HasLaw (brownianUniformWeightedSum B g a b n)
      (gaussianReal 0 (brownianUniformWeightedVariance g a b n)) μ := by
  apply hasLaw_brownianWeightedSum hB
  intro i j hij
  exact Real.toNNReal_mono (monotone_phaseEulerUniformGrid hab n (Fin.le_iff_val_le_val.mp hij))

theorem coe_brownianUniformWeightedVariance (g : ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (brownianUniformWeightedVariance g a b n : ℝ) =
      ∑ i ∈ Finset.range n, g (phaseEulerUniformGrid a b n i)^2 * ((b-a)/(n:ℝ)) := by
  have hG (i : ℕ) : 0 ≤ phaseEulerUniformGrid a b n i :=
    ha.trans (by simpa only [phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid hab n (Nat.zero_le i))
  unfold brownianUniformWeightedVariance
  rw [coe_brownianWeightedVariance (fun i j h =>
    Real.toNNReal_mono (monotone_phaseEulerUniformGrid hab n (Fin.le_iff_val_le_val.mp h)))]
  simp only [Fin.val_succ, Fin.val_castSucc, Real.coe_toNNReal _ (hG _), phaseEulerUniformGrid_step]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => g (phaseEulerUniformGrid a b n i)^2 * ((b-a)/(n:ℝ))) n

theorem phaseEulerUniformGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {n i : ℕ}
    (hn : 0 < n) (hi : i ≤ n) : phaseEulerUniformGrid a b n i ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa only [phaseEulerUniformGrid_zero] using (monotone_phaseEulerUniformGrid hab n (Nat.zero_le i))
  · simpa only [phaseEulerUniformGrid_last a b hn] using (monotone_phaseEulerUniformGrid hab n hi)

theorem dist_phaseEulerUniformGrid_le_step {a b : ℝ} {n i : ℕ}
    {x : ℝ} (hx : x ∈ Icc (phaseEulerUniformGrid a b n i) (phaseEulerUniformGrid a b n (i+1))) :
    dist (phaseEulerUniformGrid a b n i) x ≤ (b-a)/(n:ℝ) := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1), ← phaseEulerUniformGrid_step a b n i]
  exact sub_le_sub_right hx.2 _

/-- The uniform left-point variance clocks converge to the squared-weight integral. -/
theorem tendsto_brownianUniformWeightedVariance {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n => brownianUniformWeightedVariance g a b n) atTop
      (𝓝 (Real.toNNReal (∫ u in a..b, g u ^ 2))) := by
  let G (u : ℝ) := g u ^ 2
  have hG : Continuous G := hg.pow 2
  have hI : 0 ≤ ∫ u in a..b, G u :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  apply NNReal.tendsto_coe.mp
  have hNReal : ((Real.toNNReal (∫ u in a..b, G u)) : ℝ) = ∫ u in a..b, G u :=
    Real.coe_toNNReal _ hI
  change Tendsto (fun n => (brownianUniformWeightedVariance g a b n : ℝ)) atTop
    (𝓝 ((Real.toNNReal (∫ u in a..b, G u)) : ℝ))
  rw [hNReal]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (1+(b-a))
  have hη : 0 < η := div_pos hε (by linarith)
  have hUC : UniformContinuousOn G (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨d, hd, hD⟩ := (Metric.uniformContinuousOn_iff.mp hUC) η hη
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hStep.eventually_lt_const hd, eventually_gt_atTop 0] with n hnD hn
  let u := phaseEulerUniformGrid a b n
  have hStepU (i : ℕ) : u (i+1) - u i = (b-a)/(n:ℝ) := phaseEulerUniformGrid_step a b n i
  have hOrder (i : ℕ) : u i ≤ u (i+1) :=
    monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
  have hPart : (∫ x in a..b, G x) = ∑ i ∈ Finset.range n, ∫ x in u i..u (i+1), G x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hG.intervalIntegrable (u i) (u (i+1)))]
    simp [u, phaseEulerUniformGrid_last a b hn]
  have hCell (i : ℕ) (hi : i < n) :
      ‖G (u i) * ((b-a)/(n:ℝ)) - ∫ x in u i..u (i+1), G x‖ ≤ η * ((b-a)/(n:ℝ)) := by
    have hConst : (∫ _x in u i..u (i+1), G (u i)) = (u (i+1)-u i) * G (u i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hStepU i, mul_comm (G (u i)), ← hConst,
      ← intervalIntegral.integral_sub intervalIntegrable_const (hG.intervalIntegrable _ _)]
    have hBound (x : ℝ) (hx : x ∈ uIcc (u i) (u (i+1))) : ‖G (u i) - G x‖ ≤ η := by
      rw [uIcc_of_le (hOrder i)] at hx
      have hi₁ := phaseEulerUniformGrid_mem_Icc hab hn hi.le
      have hi₂ := phaseEulerUniformGrid_mem_Icc hab hn (Nat.succ_le_of_lt hi)
      have hX : x ∈ Icc a b := ⟨hi₁.1.trans hx.1, hx.2.trans hi₂.2⟩
      have hdist : dist (u i) x < d := (dist_phaseEulerUniformGrid_le_step hx).trans_lt hnD
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hD (u i) hi₁ x hX hdist).le
    have hStepPos : 0 ≤ (b-a)/(n:ℝ) := by positivity
    simpa only [Real.dist_eq, hStepU, abs_of_nonneg hStepPos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hBound x (uIoc_subset_uIcc hx)))
  have hTotal :
      ‖(∑ i ∈ Finset.range n, G (u i) * ((b-a)/(n:ℝ))) - ∫ x in a..b, G x‖ ≤ η*(b-a) := by
    rw [hPart, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => hCell i (Finset.mem_range.mp hi)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have hSmall : η*(b-a) < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1+(b-a))]
    nlinarith
  rw [coe_brownianUniformWeightedVariance g ha hab, Real.dist_eq, ← Real.norm_eq_abs]
  exact hTotal.trans_lt hSmall

end SineBetaMom

end
