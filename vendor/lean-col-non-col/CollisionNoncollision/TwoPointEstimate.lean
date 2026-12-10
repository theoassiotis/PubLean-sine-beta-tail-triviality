module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The one-dimensional real integrals in Assiotis–Suzuki,
arXiv:2607.22333v1, (2.12). These scalar estimates are independent of the
configuration-space and factorial-measure changes of variables. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- Positive-gap profile appearing in `Aε` before its spatial indicators. -/
def twoPointProfile (ε t : ℝ) : ℝ :=
  1 + 1 / (|Real.log ε| * max t ε)

/-- Positive-gap profile energy against the linear repulsion weight. -/
def twoPointProfileEnergy (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.sqrt ε, (twoPointProfile ε t) ^ 2 * t

/-- The bracket on the right-hand side of (2.12), with the split at `ε`
retained in its definition. -/
def twoPointEnergyBound (ε : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.sqrt ε, t) +
    1 / |Real.log ε| ^ 2 *
      ((∫ t in (0 : ℝ)..ε, t / ε ^ 2) +
        ∫ t in ε..Real.sqrt ε, t⁻¹)

private theorem le_sqrt_of_unit {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ε ≤ Real.sqrt ε := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

private theorem continuous_twoPointKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun t : ℝ => t / (max t ε) ^ 2) := by
  apply continuous_id.div ((continuous_id.max continuous_const).pow 2)
  intro t
  exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε)))

private theorem continuous_twoPointProfile {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (twoPointProfile ε) := by
  unfold twoPointProfile
  apply continuous_const.add
  apply continuous_const.div (continuous_const.mul (continuous_id.max continuous_const))
  intro t
  exact mul_ne_zero (abs_ne_zero.mpr (Real.log_neg hε hε1).ne)
    (ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε)))

/-- The nonsingular integral in (2.12). -/
theorem integral_gap_to_sqrt {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ t in (0 : ℝ)..Real.sqrt ε, t) = ε / 2 := by
  rw [integral_id, Real.sq_sqrt hε]
  ring

/-- The contribution below the regularisation scale. -/
theorem integral_gap_div_scale_sq {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (0 : ℝ)..ε, t / ε ^ 2) = 1 / 2 := by
  rw [intervalIntegral.integral_div, integral_id]
  field_simp
  ring

/-- The logarithmic contribution above the regularisation scale. -/
theorem integral_inv_gap_to_sqrt {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ t in ε..Real.sqrt ε, t⁻¹) = |Real.log ε| / 2 := by
  rw [integral_inv_of_pos hε (Real.sqrt_pos.mpr hε),
    Real.log_div (Real.sqrt_pos.mpr hε).ne' hε.ne', Real.log_sqrt hε.le,
    abs_of_neg (Real.log_neg hε hε1)]
  ring

/-- Split the singular profile integral at exactly `ε`, as in (2.12). -/
theorem integral_gap_div_max_sq_split {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ t in (0 : ℝ)..Real.sqrt ε, t / (max t ε) ^ 2) =
      (∫ t in (0 : ℝ)..ε, t / ε ^ 2) +
        ∫ t in ε..Real.sqrt ε, t⁻¹ := by
  have hc := continuous_twoPointKernel hε
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε (Real.sqrt ε))]
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hε.le] at ht
    dsimp only
    rw [max_eq_right ht.2]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_sqrt_of_unit hε hε1)] at ht
    dsimp only
    rw [max_eq_left ht.1]
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hε ht.1)
    field_simp

/-- Exact evaluation of the critical logarithmic kernel. -/
theorem integral_gap_div_max_sq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ t in (0 : ℝ)..Real.sqrt ε, t / (max t ε) ^ 2) =
      (1 + |Real.log ε|) / 2 := by
  rw [integral_gap_div_max_sq_split hε hε1,
    integral_gap_div_scale_sq hε, integral_inv_gap_to_sqrt hε hε1]
  ring

/-- Explicit value of the bracket in (2.12). -/
theorem twoPointEnergyBound_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    twoPointEnergyBound ε =
      ε / 2 + 1 / (2 * |Real.log ε| ^ 2) + 1 / (2 * |Real.log ε|) := by
  have hlog : |Real.log ε| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hε hε1).ne
  rw [twoPointEnergyBound, integral_gap_to_sqrt hε.le,
    integral_gap_div_scale_sq hε, integral_inv_gap_to_sqrt hε hε1]
  field_simp
  ring

/-- The square of the positive-gap profile is controlled by twice the bracket
in (2.12), using `(1+a)² ≤ 2(1+a²)`. -/
theorem twoPointProfileEnergy_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    twoPointProfileEnergy ε ≤ 2 * twoPointEnergyBound ε := by
  have hc := continuous_twoPointKernel hε
  have hp := continuous_twoPointProfile hε hε1
  have hlog : |Real.log ε| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hε hε1).ne
  have hI : twoPointProfileEnergy ε ≤
      ∫ t in (0 : ℝ)..Real.sqrt ε,
        2 * (t + (1 / |Real.log ε| ^ 2) * (t / (max t ε) ^ 2)) := by
    apply intervalIntegral.integral_mono_on (Real.sqrt_nonneg ε)
      ((hp.pow 2).mul continuous_id |>.intervalIntegrable _ _)
      (continuous_const.mul (continuous_id.add (continuous_const.mul hc))
        |>.intervalIntegrable _ _)
    intro t ht
    have hm : max t ε ≠ 0 := ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε))
    have halg : (1 / (|Real.log ε| * max t ε)) ^ 2 * t =
        (1 / |Real.log ε| ^ 2) * (t / (max t ε) ^ 2) := by ring
    have hs : (1 + 1 / (|Real.log ε| * max t ε)) ^ 2 ≤
        2 * (1 + (1 / (|Real.log ε| * max t ε)) ^ 2) := by
      nlinarith [sq_nonneg (1 - 1 / (|Real.log ε| * max t ε))]
    have := mul_le_mul_of_nonneg_right hs ht.1
    dsimp [twoPointProfile]
    nlinarith [halg]
  refine hI.trans_eq ?_
  have hadd := intervalIntegral.integral_add
    (f := fun t : ℝ => t)
    (g := fun t : ℝ => (1 / |Real.log ε| ^ 2) * (t / (max t ε) ^ 2))
    (continuous_id.intervalIntegrable (μ := volume) 0 (Real.sqrt ε))
    ((continuous_const.mul hc).intervalIntegrable 0 (Real.sqrt ε))
  rw [intervalIntegral.integral_const_mul, hadd,
    intervalIntegral.integral_const_mul,
    integral_gap_div_max_sq_split hε hε1]
  rfl

/-- A directly usable scalar upper bound, with each vanishing term displayed. -/
theorem twoPointProfileEnergy_le_explicit {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    twoPointProfileEnergy ε ≤
      ε + 1 / |Real.log ε| ^ 2 + 1 / |Real.log ε| := by
  calc
    twoPointProfileEnergy ε ≤ 2 * twoPointEnergyBound ε :=
      twoPointProfileEnergy_le hε hε1
    _ = ε + 1 / |Real.log ε| ^ 2 + 1 / |Real.log ε| := by
      rw [twoPointEnergyBound_eq hε hε1]
      ring

/-- Decay of the exact bracket in (2.12), including the critical
`1 / |log ε|` contribution. -/
theorem twoPointEnergyBound_tendsto_zero :
    Tendsto twoPointEnergyBound (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun ε : ℝ => 1 / |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, one_div, abs_inv, abs_zero] using
      (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).abs
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((he.div_const 2).add ((hi.pow 2).div_const 2)).add (hi.div_const 2)
  have heq : twoPointEnergyBound =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => ε / 2 + (1 / |Real.log ε|) ^ 2 / 2 + (1 / |Real.log ε|) / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    rw [twoPointEnergyBound_eq hε hε1]
    ring
  simpa using ht.congr' heq.symm

/-- The scalar two-point profile energy vanishes at the linear repulsion
threshold. The remaining factorial-measure estimate uses symmetry and translation. -/
theorem twoPointCutoffEnergy_tendsto_zero :
    Tendsto twoPointProfileEnergy (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : Tendsto (fun ε => 2 * twoPointEnergyBound ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul twoPointEnergyBound_tendsto_zero
  apply squeeze_zero' _ _ hbound
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply intervalIntegral.integral_nonneg (Real.sqrt_nonneg ε)
    intro t ht
    exact mul_nonneg (sq_nonneg _) ht.1
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact twoPointProfileEnergy_le hε hε1

end
end CollisionNoncollision
