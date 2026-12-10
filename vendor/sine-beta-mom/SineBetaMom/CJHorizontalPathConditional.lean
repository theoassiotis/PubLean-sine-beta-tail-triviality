module

public import SineBetaMom.CJHorizontalPathMaximal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- A weighted maximum over any finite block reduces to the smallest barrier
on that block. The retained coefficients may be zero before the block begins. -/
theorem cjHorizontal_pearson_weighted_block {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (I : Finset ℕ) (b : ℕ → ℝ) {B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hI : ∀ k ∈ I, k ≤ n)
    (hb : ∀ k ∈ I, B ≤ b k) :
    (Measure.pi fun j => cjPearsonLaw (m j))
      {z | ∃ k ∈ I, R * b k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ENNReal.ofReal (4 * (∑ j, c j ^ (2 : ℕ) / (2 * m j - 3)) / (R * B) ^ (2 : ℕ)) := by
  apply (measure_mono ?_).trans (cjHorizontal_pearson_tail_maximal m c hm (mul_pos hR hB))
  rintro z ⟨k, hk, hz⟩
  exact ⟨k, hI k hk, (mul_le_mul_of_nonneg_left (hb k hk) hR.le).trans hz⟩

/-- The deterministic vertical barrier controls the full conditional
variance. This applies equally to a truncated bulk and to a fixed block. -/
theorem cjHorizontal_vertical_variance_le {n : ℕ} (m A : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (y : Fin (n + 1) → ℝ)
    (hy : ∀ j : Fin n, |y j.castSucc| ≤ A j ∧ |y j.succ| ≤ A j) :
    (∑ j : Fin n, (y j.castSucc + y j.succ) ^ (2 : ℕ) / (2 * m j - 3)) ≤
      4 * ∑ j : Fin n, A j ^ (2 : ℕ) / (2 * m j - 3) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hA : 0 ≤ A j := (abs_nonneg _).trans (hy j).1
  have hAbs : |y j.castSucc + y j.succ| ≤ 2 * A j :=
    (abs_add_le _ _).trans (by linarith [(hy j).1, (hy j).2])
  have hSq : (y j.castSucc + y j.succ) ^ (2 : ℕ) ≤ 4 * A j ^ (2 : ℕ) := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hA)).mpr hAbs
    nlinarith [sq_abs (y j.castSucc + y j.succ)]
  calc
    _ ≤ (4 * A j ^ (2 : ℕ)) / (2 * m j - 3) :=
      div_le_div_of_nonneg_right hSq (by linarith [hm j])
    _ = _ := by ring

/-- Conditioning on independent vertical coordinates is ordinary product
integration. A uniform fiber bound on a measurable good event remains the
same bound after averaging over all vertical realizations. -/
theorem cjHorizontal_product_good_bound {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ] [SFinite ν]
    {E : Set (Y × Z)} (hE : MeasurableSet E) {C : ENNReal}
    (hFiber : ∀ y, ν (Prod.mk y ⁻¹' E) ≤ C) : μ.prod ν E ≤ C := by
  rw [Measure.prod_apply hE]
  exact (lintegral_mono hFiber).trans_eq (by simp)

/-- Horizontal maximal estimate conditional on a random vertical path.
There is no regular-conditional-probability or extra independence premise:
the sampling law explicitly is the product of the vertical law and Pearson law. -/
theorem cjHorizontal_conditional_pearson_maximal {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (c : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) {A : Set Y} (hA : MeasurableSet A)
    {V R : ℝ} (hR : 0 < R)
    (hVariance : ∀ y ∈ A, (∑ j, c y j ^ (2 : ℕ) / (2 * m j - 3)) ≤ V) :
    μ.prod (Measure.pi fun j => cjPearsonLaw (m j))
      {p | p.1 ∈ A ∧ ∃ k ≤ n,
        R ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} ≤
      ENNReal.ofReal (4 * V / R ^ (2 : ℕ)) := by
  let _ (j : Fin n) := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ m j by linarith [hm j])
  have hPartial (k : ℕ) : Measurable (fun p : Y × (Fin n → ℝ) => cjHorizontalPartial (c p.1) k p.2) := by
    apply Finset.measurable_sum
    intro j _
    exact ((hc j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have hTail : MeasurableSet {p : Y × (Fin n → ℝ) | ∃ k ≤ n,
      R ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} := by
    have hSet : {p : Y × (Fin n → ℝ) | ∃ k ≤ n,
        R ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} =
        ⋃ k : ℕ, {p | k ≤ n ∧
          R ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} := by
      ext p
      simp
    rw [hSet]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n
    · have hAbs : Measurable (fun p : Y × (Fin n → ℝ) =>
          |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hPartial n).sub (hPartial k)).norm
      simpa only [hk, true_and] using (measurableSet_le measurable_const hAbs)
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  apply cjHorizontal_product_good_bound ((hA.preimage measurable_fst).inter hTail)
  intro y
  change (Measure.pi fun j => cjPearsonLaw (m j))
    {z | y ∈ A ∧ ∃ k ≤ n, R ≤ |cjHorizontalPartial (c y) n z - cjHorizontalPartial (c y) k z|} ≤ _
  by_cases hy : y ∈ A
  · simp only [hy, true_and]
    apply (cjHorizontal_pearson_tail_maximal m (c y) hm hR).trans
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hVariance y hy) (by norm_num)) (sq_nonneg R)
  · simp [hy]

end SineBetaMom

end
