module

public import SineBetaMom.CJGaussianHorizontalConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Exact prefix form for comparison with finite stochastic-integral sums. -/
theorem cjGaussianHorizontalDifference_eq_sum {n : ℕ}
    (dclock c d : Fin n → ℝ) (k : ℕ) (z : Fin n → ℝ × ℝ) :
    cjGaussianHorizontalDifference dclock c d k z =
      ∑ j : Fin n, if j.val < k then
        Real.sqrt (dclock j) * (c j * (z j).1 - d j * (z j).2) else 0 := by
  simp [cjGaussianHorizontalDifference, cjGaussianHorizontalPartial,
    cjVerticalPrefixIndices, Finset.sum_filter]

/-- The difference of the two finite stochastic-integral sums is the
paired-coordinate difference used by the maximal estimate. -/
theorem cjGaussianHorizontalDifference_eq_sub {n : ℕ}
    (dclock c d : Fin n → ℝ) (k : ℕ) (z : Fin n → ℝ × ℝ) :
    cjGaussianHorizontalDifference dclock c d k z =
      (∑ j ∈ cjVerticalPrefixIndices n k, Real.sqrt (dclock j) * c j * (z j).1) -
        ∑ j ∈ cjVerticalPrefixIndices n k, Real.sqrt (dclock j) * d j * (z j).2 := by
  unfold cjGaussianHorizontalDifference cjGaussianHorizontalPartial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Uniform conditional error estimate. With `E[g_j²]≤1`, the total
horizontal variance budget is exactly `2 (M² e+r²) Σ dclock_j`.
The coefficient conditions are required only on the measurable good set. -/
theorem cjGaussianHorizontal_conditional_difference_maximal_uniform
    {Y : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η] {n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hP : ∀ j, MemLp Prod.fst 2 (κ j)) (hG : ∀ j, MemLp Prod.snd 2 (κ j))
    (hMeanP : ∀ j, (∫ a, a.1 ∂κ j) = 0) (hMeanG : ∀ j, (∫ a, a.2 ∂κ j) = 0)
    (dclock : Fin n → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    {M r e : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (c d : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) (hd : ∀ j, Measurable (fun y => d y j))
    {A : Set Y} (hA : MeasurableSet A)
    (hCoeff : ∀ y ∈ A, ∀ j, |c y j| ≤ M)
    (hDiff : ∀ y ∈ A, ∀ j, |c y j - d y j| ≤ r)
    (hError : ∀ j, (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ j) ≤ e)
    (hGaussian : ∀ j, (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ j) ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    η.prod (Measure.pi κ) {a | ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} ≤
      η Aᶜ + ENNReal.ofReal (2 * (M ^ (2 : ℕ) * e + r ^ (2 : ℕ)) * (∑ j, dclock j) /
        R ^ (2 : ℕ)) := by
  have h := cjGaussianHorizontal_conditional_difference_maximal (η := η) κ hP hG hMeanP hMeanG
    dclock (fun _ => M) (fun _ => r) (fun _ => e) (fun _ => 1) hClock
    (fun _ => hM) (fun _ => hr) c d hc hd hA hCoeff hDiff hError hGaussian hR
  apply h.trans_eq
  congr 2
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SineBetaMom

end
