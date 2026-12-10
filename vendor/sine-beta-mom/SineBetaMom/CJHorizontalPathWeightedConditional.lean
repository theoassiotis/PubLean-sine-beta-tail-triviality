module

public import SineBetaMom.CJHorizontalPathAbel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Conditional weighted maximal bound. Applies to symmetrically clipped
Pearson coordinates as well as the square-integrable bulk. -/
theorem cjHorizontal_conditional_weighted_maximal {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {n : ℕ} (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hL2 : ∀ j, MemLp (fun x : ℝ => x) 2 (ν j))
    (hMean : ∀ j, (∫ x, x ∂ν j) = 0) (w : ℕ → ℝ)
    (hw : ∀ k < n, 0 < w k) (hAnti : ∀ k < n - 1, w (k + 1) ≤ w k) (c : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) {A : Set Y} (hA : MeasurableSet A)
    {V R : ℝ} (hR : 0 < R)
    (hVariance : ∀ y ∈ A, (∑ j, (c y j / w j.val) ^ (2 : ℕ) * (∫ x, x ^ (2 : ℕ) ∂ν j)) ≤ V) :
    μ.prod (Measure.pi ν)
      {p | p.1 ∈ A ∧ ∃ k < n,
        R * w k ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} ≤
      ENNReal.ofReal (16 * V / R ^ (2 : ℕ)) := by
  have hPartial (k : ℕ) : Measurable (fun p : Y × (Fin n → ℝ) => cjHorizontalPartial (c p.1) k p.2) := by
    apply Finset.measurable_sum
    intro j _
    exact ((hc j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have hTail : MeasurableSet {p : Y × (Fin n → ℝ) | ∃ k < n,
      R * w k ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} := by
    have hSet : {p : Y × (Fin n → ℝ) | ∃ k < n,
        R * w k ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} =
        ⋃ k : ℕ, {p | k < n ∧
          R * w k ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} := by
      ext p
      simp
    rw [hSet]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k < n
    · have hAbs : Measurable (fun p : Y × (Fin n → ℝ) =>
          |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hPartial n).sub (hPartial k)).norm
      simpa only [hk, true_and] using (measurableSet_le measurable_const hAbs)
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  apply cjHorizontal_product_good_bound ((hA.preimage measurable_fst).inter hTail)
  intro y
  change (Measure.pi ν)
    {z | y ∈ A ∧ ∃ k < n, R * w k ≤ |cjHorizontalPartial (c y) n z - cjHorizontalPartial (c y) k z|} ≤ _
  by_cases hy : y ∈ A
  · simp only [hy, true_and]
    apply (cjHorizontal_weighted_maximal (c y) hL2 hMean w hw hAnti hR).trans
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hVariance y hy) (by norm_num)) (sq_nonneg R)
  · simp [hy]


end SineBetaMom

end
