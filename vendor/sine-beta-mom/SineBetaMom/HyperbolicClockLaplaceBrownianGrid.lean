module

public import SineBetaMom.HyperbolicClockLaplaceWalk
public import SineBetaMom.BrownianIncrementCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaMom

/-- The deterministic grid of physical times for the Brownian log-height. -/
def hyperbolicClockGridTime (h : ℝ≥0) (j : ℕ) : ℝ≥0 := (j : ℝ≥0)*h

/-- The sampled drifted Brownian log-height. -/
def hyperbolicClockGridLogHeight (c : ℝ) (h : ℝ≥0) (p : OneSidedRealPath) (j : ℕ) : ℝ :=
  p (hyperbolicClockGridTime h j) - c * (hyperbolicClockGridTime h j : ℝ)

/-- Independent standardized Brownian increments along the uniform grid,
with optional deterministic starting index. -/
noncomputable def hyperbolicClockGridGaussianRow (h : ℝ≥0) (k n : ℕ) (p : OneSidedRealPath) :
    Fin n → ℝ :=
  brownianGridStandardIncrement (fun i : Fin (n+1) => hyperbolicClockGridTime h (k+i.val)) p

theorem hyperbolicClockGridTime_succ (h : ℝ≥0) (j : ℕ) :
    hyperbolicClockGridTime h (j+1) = hyperbolicClockGridTime h j + h := by
  simp [hyperbolicClockGridTime, Nat.cast_succ, add_mul]

private theorem hyperbolicClockGridTime_strictMono {h : ℝ≥0} (hh : 0 < h) :
    StrictMono (hyperbolicClockGridTime h) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh

theorem hasLaw_hyperbolicClockGridGaussianRow {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {h : ℝ≥0} (hh : 0 < h) (k n : ℕ) :
    HasLaw (hyperbolicClockGridGaussianRow h k n)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) μ := by
  exact hasLaw_brownianGridStandardIncrement
    (fun i j hij => hyperbolicClockGridTime_strictMono hh (Nat.add_lt_add_left hij k)) hB

private theorem hyperbolicClockGridGaussianRow_apply (h : ℝ≥0) (k n : ℕ)
    (p : OneSidedRealPath) (i : Fin n) :
    hyperbolicClockGridGaussianRow h k n p i =
      (Real.sqrt (h : ℝ))⁻¹ * (p (hyperbolicClockGridTime h (k+i.val+1)) -
        p (hyperbolicClockGridTime h (k+i.val))) := by
  unfold hyperbolicClockGridGaussianRow brownianGridStandardIncrement brownianGridIncrement
  simp only [Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc]
  rw [hyperbolicClockGridTime_succ, add_tsub_cancel_left]

private theorem hyperbolicClockGridGaussianRow_tail (h : ℝ≥0) (k n : ℕ)
    (p : OneSidedRealPath) :
    (fun i : Fin n => hyperbolicClockGridGaussianRow h k (n+1) p i.succ) =
      hyperbolicClockGridGaussianRow h (k+1) n p := by
  ext i
  rw [hyperbolicClockGridGaussianRow_apply, hyperbolicClockGridGaussianRow_apply]
  simp only [Fin.val_succ]
  have hIdx : k + (i.val+1) = k+1+i.val := by omega
  rw [hIdx]

private theorem hyperbolicClockGridLogHeight_step (c : ℝ) {h : ℝ≥0} (hh : 0 < h)
    (k n : ℕ) (p : OneSidedRealPath) :
    hyperbolicClockGridLogHeight c h p k +
      Real.sqrt (h : ℝ) * hyperbolicClockGridGaussianRow h k (n+1) p 0 - c * (h : ℝ) =
      hyperbolicClockGridLogHeight c h p (k+1) := by
  rw [hyperbolicClockGridGaussianRow_apply]
  simp only [Fin.val_zero, Nat.add_zero]
  rw [show Real.sqrt (h : ℝ) * ((Real.sqrt (h : ℝ))⁻¹ *
      (p (hyperbolicClockGridTime h (k+1)) - p (hyperbolicClockGridTime h k))) =
        p (hyperbolicClockGridTime h (k+1)) - p (hyperbolicClockGridTime h k) by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (NNReal.coe_pos.mpr hh)).ne', one_mul]]
  unfold hyperbolicClockGridLogHeight
  have hTime : (hyperbolicClockGridTime h (k+1) : ℝ) = (hyperbolicClockGridTime h k : ℝ) + (h : ℝ) := by
    rw [hyperbolicClockGridTime_succ, NNReal.coe_add]
  rw [hTime]
  ring

/-- The Gaussian recursion on a Brownian row is exactly the terminal test
with the left-point variance clock on that same row. -/
theorem hyperbolicClockGaussianWalkTest_eq_sampled {h : ℝ≥0} (hh : 0 < h)
    (c rate : ℝ) (p : OneSidedRealPath) (k n : ℕ) :
    hyperbolicClockGaussianWalkTest c rate h n (hyperbolicClockGridLogHeight c h p k)
      (hyperbolicClockGridGaussianRow h k n p) =
      Real.exp (-((h : ℝ) * ∑ j ∈ Finset.range n,
        rate * Real.exp (2*hyperbolicClockGridLogHeight c h p (k+j)))) *
          hyperbolicClockLaplace c rate (hyperbolicClockGridLogHeight c h p (k+n)) := by
  induction n generalizing k with
  | zero => simp [hyperbolicClockGaussianWalkTest]
  | succ n ih =>
    rw [hyperbolicClockGaussianWalkTest, hyperbolicClockGridGaussianRow_tail,
      hyperbolicClockGridLogHeight_step c hh k n p, ih]
    have hSum : (∑ j ∈ Finset.range (n+1),
        rate * Real.exp (2*hyperbolicClockGridLogHeight c h p (k+j))) =
          (rate * Real.exp (2*hyperbolicClockGridLogHeight c h p k)) +
            ∑ j ∈ Finset.range n, rate * Real.exp (2*hyperbolicClockGridLogHeight c h p (k+1+j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 4
      omega
    rw [hSum, hyperbolicClockGaussianKill, ← mul_assoc, ← Real.exp_add]
    congr 1
    · congr 1
      ring
    · congr 2
      omega

end SineBetaMom

end
