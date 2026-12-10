module

public import SineBetaMom.CJGaussianProductSecondMoment
import SineBetaMom.CJHorizontalPathMaximal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Uniform finite-prefix comparison of two mean-one product martingales.
The bound depends on the sum of the coordinate clock increments and on
the mean-square error per unit of clock. -/
theorem cjGaussianPairedProduct_sub_maximal {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a b : Fin n → E → ℝ} (haM : ∀ j, Measurable (a j)) (hbM : ∀ j, Measurable (b j))
    (ha : ∀ j, MemLp (a j) 2 (μ j)) (hb : ∀ j, MemLp (b j) 2 (μ j))
    (haMean : ∀ j, (∫ v, a j v ∂μ j) = 1) (hbMean : ∀ j, (∫ v, b j v ∂μ j) = 1)
    (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hVa : ∀ j, (∫ v, (a j v - 1)^2 ∂μ j) ≤ A * d j)
    (hVb : ∀ j, (∫ v, (b j v - 1)^2 ∂μ j) ≤ A * d j)
    (hErr : ∀ j, (∫ v, (a j v - b j v)^2 ∂μ j) ≤ e * d j)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ) {x | ∃ k ≤ n, ε ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|} ≤
      ENNReal.ofReal ((2 * Real.exp (A * ∑ j, d j) * Real.sqrt (A*e) * ∑ j, d j) / ε^2) := by
  have hmA := martingale_cjGaussianPairedProduct haM (fun j => (ha j).integrable (by norm_num)) haMean
  have hmB := martingale_cjGaussianPairedProduct hbM (fun j => (hb j).integrable (by norm_num)) hbMean
  have hm := hmA.sub hmB
  have hSq (k : ℕ) : Integrable
      (fun x => ((cjGaussianPairedProduct a - cjGaussianPairedProduct b) k x)^2) (Measure.pi μ) :=
    ((memLp_cjGaussianPairedProduct haM ha k).sub (memLp_cjGaussianPairedProduct hbM hb k)).integrable_sq
  have hBound := cjHorizontal_martingale_maximal hm hSq n hε
  have hTerm := integral_cjGaussianPairedProduct_sub_sq_le haM hbM ha hb haMean hbMean
    d hd hA he hVa hVb hErr
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hTerm (sq_nonneg _)

/-- One mean-one row is bounded in probability uniformly over all its
prefixes, with the same clock bound. -/
theorem cjGaussianPairedProduct_maximal {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a : Fin n → E → ℝ} (haM : ∀ j, Measurable (a j)) (ha : ∀ j, MemLp (a j) 2 (μ j))
    (haMean : ∀ j, (∫ v, a j v ∂μ j) = 1)
    (d : Fin n → ℝ) {A : ℝ}
    (hVar : ∀ j, (∫ v, (a j v - 1)^2 ∂μ j) ≤ A * d j)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ) {x | ∃ k ≤ n, ε ≤ |cjGaussianPairedProduct a k x|} ≤
      ENNReal.ofReal (Real.exp (A * ∑ j, d j) / ε^2) := by
  have hm := martingale_cjGaussianPairedProduct haM (fun j => (ha j).integrable (by norm_num)) haMean
  have h := cjHorizontal_martingale_maximal hm (fun k => (memLp_cjGaussianPairedProduct haM ha k).integrable_sq) n hε
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (integral_cjGaussianPairedProduct_sq_le ha haMean d hVar) (sq_nonneg _)))

end SineBetaMom

end
