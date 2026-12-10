module

public import SineBetaMom.CJHorizontalPathMartingale
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Exact tail telescoping, including the actual last horizontal increment. -/
theorem cjHorizontal_endpoint_tail {n j : ℕ} (hj : j ≤ n) (x y z : ℕ → ℝ)
    (hStep : ∀ k < n, x (k + 1) = x k + z k * (y k + y (k + 1))) :
    x n - x j = ∑ k ∈ Finset.Ico j n, z k * (y k + y (k + 1)) := by
  rw [← Finset.sum_Ico_sub x hj]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hStep k (Finset.mem_Ico.mp hk).2]
  ring

/-- At the terminal boundary the next vertical coordinate is zero; no
artificial extension of the preterminal vertical power bound is required. -/
theorem cjHorizontal_last_increment {n : ℕ} (x y z : ℕ → ℝ)
    (hStep : x (n + 1) = x n + z n * (y n + y (n + 1))) (hEnd : y (n + 1) = 0) :
    x (n + 1) - x n = z n * y n := by
  rw [hStep, hEnd]
  ring

/-- Any fractional order strictly between zero and one is safe for all
Pearson shapes occurring in the real nonnegative-tilt row, including δ=0's
Cauchy terminal coordinate. No first-moment or variance claim is made there. -/
theorem cjHorizontal_endpoint_fractional_moment {m r : ℝ} (hm : 1 ≤ m)
    (hr : 0 < r) (hr₁ : r < 1) :
    Integrable (fun x => |x| ^ r) (cjPearsonLaw m) ∧
      (∫ x, |x| ^ r ∂cjPearsonLaw m) =
        beta ((r + 1) / 2) (m - (r + 1) / 2) / beta (1 / 2) (m - 1 / 2) := by
  have hm₀ : 1 / 2 < m := by linarith
  have hrm : (r + 1) / 2 < m := by linarith
  exact ⟨integrable_cjPearson_abs_rpow hm₀ (by linarith) hrm,
    integral_cjPearson_abs_rpow hm₀ (by linarith) hrm⟩

/-- A safe fractional Markov bound for a single low-rank/terminal coordinate. -/
theorem cjHorizontal_endpoint_fractional_tail {m r R : ℝ} (hm : 1 ≤ m)
    (hr : 0 < r) (hr₁ : r < 1) (hR : 0 < R) :
    (cjPearsonLaw m).real {x | R ≤ |x|} ≤
      (beta ((r + 1) / 2) (m - (r + 1) / 2) / beta (1 / 2) (m - 1 / 2)) / R ^ r := by
  obtain ⟨hi, hMoment⟩ := cjHorizontal_endpoint_fractional_moment hm hr hr₁
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x : ℝ => Real.rpow_nonneg (abs_nonneg x) r) hi (R ^ r)
  have hSet : {x : ℝ | R ^ r ≤ |x| ^ r} = {x : ℝ | R ≤ |x|} := by
    ext x
    exact Real.rpow_le_rpow_iff hR.le (abs_nonneg x) hr
  rw [hSet, hMoment] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hR r)).mpr (by simpa only [mul_comm] using h)

end SineBetaMom

end
