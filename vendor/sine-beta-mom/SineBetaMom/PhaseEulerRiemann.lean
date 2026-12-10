module

public import SineBetaMom.PhaseEulerUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace SineBetaMom

/-- Left Riemann sums on the uniform grid used by the phase equation. -/
noncomputable def phaseEulerRiemannSum (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (phaseEulerUniformGrid a b n (i+1) - phaseEulerUniformGrid a b n i) *
      f (phaseEulerUniformGrid a b n i)

theorem abs_phaseEulerRiemannSum_le {a b C : ℝ} (hab : a ≤ b) (hC0 : 0 ≤ C)
    (n : ℕ) {f : ℝ → ℝ} (hC : ∀ t ∈ Icc a b, |f t| ≤ C) :
    |phaseEulerRiemannSum a b n f| ≤ C * (b-a) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [phaseEulerRiemannSum] using mul_nonneg hC0 (sub_nonneg.mpr hab)
  let τ := phaseEulerUniformGrid a b n
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab n
  have h0 : τ 0 = a := phaseEulerUniformGrid_zero a b n
  have h1 : τ n = b := phaseEulerUniformGrid_last a b hn
  change |∑ i ∈ Finset.range n, (τ (i+1)-τ i) * f (τ i)| ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range n, |(τ (i+1)-τ i) * f (τ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (τ (i+1)-τ i) * C := by
      apply Finset.sum_le_sum
      intro i hi
      have hPos : 0 ≤ τ (i+1)-τ i := sub_nonneg.mpr (hτ (Nat.le_succ i))
      rw [abs_mul, abs_of_nonneg hPos]
      refine mul_le_mul_of_nonneg_left (hC _ ⟨?_, ?_⟩) hPos
      · exact h0.ge.trans (hτ (Nat.zero_le _))
      · exact (hτ (Finset.mem_range.mp hi).le).trans h1.le
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub, h0, h1, mul_comm]

/-- For a continuous real integrand the left Riemann sums converge to
the Lebesgue integral over the compact interval. -/
theorem tendsto_phaseEulerRiemannSum {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => phaseEulerRiemannSum a b n f) atTop (𝓝 (∫ t in Icc a b, f t)) := by
  let L := b-a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hU := isCompact_Icc.uniformContinuousOn_of_continuous hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (L+1)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨d, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp hU e he
  have hI : Tendsto (fun n : ℕ => L/(n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul L
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h
  filter_upwards [eventually_gt_atTop (0 : ℕ), hI.eventually_lt_const hd] with n hn hMesh
  let τ := phaseEulerUniformGrid a b n
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab n
  have h0 : τ 0 = a := phaseEulerUniformGrid_zero a b n
  have h1 : τ n = b := phaseEulerUniformGrid_last a b hn
  have hMem (i : ℕ) (hi : i ≤ n) : τ i ∈ Icc a b :=
    ⟨h0.ge.trans (hτ (Nat.zero_le _)), (hτ hi).trans h1.le⟩
  have hCell (i : ℕ) (hi : i < n) :
      Icc (τ i) (τ (i+1)) ⊆ Icc a b :=
    Icc_subset_Icc (hMem i hi.le).1 (hMem (i+1) (Nat.succ_le_of_lt hi)).2
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (τ i) (τ (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hτ (Nat.le_succ i))]
    exact hf.mono (hCell i hi)
  have hSum : (∫ t in Icc a b, f t) = ∑ i ∈ Finset.range n, ∫ t in τ i..τ (i+1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hInt, h0, h1,
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [Real.dist_eq, hSum]
  change |(∑ i ∈ Finset.range n, (τ (i+1)-τ i) * f (τ i)) -
    (∑ i ∈ Finset.range n, ∫ t in τ i..τ (i+1), f t)| < _
  rw [← Finset.sum_sub_distrib]
  have hEach (i : ℕ) (hi : i < n) :
      |(τ (i+1)-τ i) * f (τ i) - ∫ t in τ i..τ (i+1), f t| ≤ e * (τ (i+1)-τ i) := by
    have hConst : (∫ _t in τ i..τ (i+1), f (τ i)) = (τ (i+1)-τ i) * f (τ i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hConst, ← intervalIntegral.integral_sub intervalIntegrable_const (hInt i hi)]
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := τ i) (b := τ (i+1)) (C := e) ?_).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr (hτ (Nat.le_succ i)))]
    · intro t ht
      have ht' : t ∈ Icc (τ i) (τ (i+1)) := by
        have h := uIoc_subset_uIcc ht
        rwa [uIcc_of_le (hτ (Nat.le_succ i))] at h
      have hDist : dist (τ i) t < d := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
        have hBound := sub_le_sub_right ht'.2 (τ i)
        have hs : τ (i+1)-τ i = L/(n : ℝ) := phaseEulerUniformGrid_step a b n i
        exact (hBound.trans_eq hs).trans_lt hMesh
      simpa only [Real.norm_eq_abs, Real.dist_eq] using
        (hδ (τ i) (hMem i hi.le) t (hCell i hi ht') hDist).le
  calc
    _ ≤ ∑ i ∈ Finset.range n, |(τ (i+1)-τ i) * f (τ i) - ∫ t in τ i..τ (i+1), f t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, e * (τ (i+1)-τ i) :=
      Finset.sum_le_sum fun i hi => hEach i (Finset.mem_range.mp hi)
    _ = e * L := by rw [← Finset.mul_sum, Finset.sum_range_sub, h0, h1]
    _ < ε := by
      dsimp only [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < L+1)]
      nlinarith

end SineBetaMom

end
