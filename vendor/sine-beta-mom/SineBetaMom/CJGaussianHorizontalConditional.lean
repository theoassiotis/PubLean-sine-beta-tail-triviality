module

public import SineBetaMom.CJGaussianHorizontalVariance

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Deterministic-environment estimate, with a separate error budget at
each time step and unrestricted within-pair dependence. -/
theorem cjGaussianHorizontal_difference_maximal {n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hP : ∀ j, MemLp Prod.fst 2 (κ j)) (hG : ∀ j, MemLp Prod.snd 2 (κ j))
    (hMeanP : ∀ j, (∫ a, a.1 ∂κ j) = 0) (hMeanG : ∀ j, (∫ a, a.2 ∂κ j) = 0)
    (dclock c d M r e v : Fin n → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    (hM : ∀ j, 0 ≤ M j) (hr : ∀ j, 0 ≤ r j)
    (hc : ∀ j, |c j| ≤ M j) (hcd : ∀ j, |c j - d j| ≤ r j)
    (hError : ∀ j, (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ j) ≤ e j)
    (hGaussian : ∀ j, (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ j) ≤ v j)
    {R : ℝ} (hR : 0 < R) :
    (Measure.pi κ) {z | ∃ k ≤ n, R ≤ |cjGaussianHorizontalDifference dclock c d k z|} ≤
      ENNReal.ofReal ((∑ j, 2 * dclock j * (M j ^ (2 : ℕ) * e j + r j ^ (2 : ℕ) * v j)) /
        R ^ (2 : ℕ)) := by
  have h := cjGaussianHorizontal_product_maximal κ
    (fun j a => Real.sqrt (dclock j) * (c j * a.1 - d j * a.2))
    (fun _ => by fun_prop)
    (fun j => cjGaussianHorizontal_memLp_increment (hP j) (hG j) _ _ _)
    (fun j => cjGaussianHorizontal_mean_increment (hP j) (hG j) (hMeanP j) (hMeanG j) _ _ _) hR
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg R)
  exact Finset.sum_le_sum fun j _ =>
    cjGaussianHorizontal_increment_budget (hP j) (hG j) (hClock j) (hM j) (hr j)
      (hc j) (hcd j) (hError j) (hGaussian j)

/-- The path difference is jointly measurable in the vertical environment
and the independent row of coupled horizontal pairs. -/
theorem measurable_cjGaussianHorizontalDifference {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} (dclock : Fin n → ℝ) (c d : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) (hd : ∀ j, Measurable (fun y => d y j)) (k : ℕ) :
    Measurable (fun a : Y × (Fin n → ℝ × ℝ) =>
      cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2) := by
  unfold cjGaussianHorizontalDifference cjGaussianHorizontalPartial
  apply Finset.measurable_sum
  intro j _
  have hZ : Measurable (fun a : Y × (Fin n → ℝ × ℝ) => a.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact ((((hc j).comp measurable_fst).mul (measurable_fst.comp hZ)).sub
    (((hd j).comp measurable_fst).mul (measurable_snd.comp hZ))).const_mul _

theorem measurableSet_cjGaussianHorizontalDifference_max {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} (dclock : Fin n → ℝ) (c d : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) (hd : ∀ j, Measurable (fun y => d y j)) (R : ℝ) :
    MeasurableSet {a : Y × (Fin n → ℝ × ℝ) | ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} := by
  have hSet : {a : Y × (Fin n → ℝ × ℝ) | ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} =
      ⋃ k : ℕ, {a | k ≤ n ∧
        R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} := by ext a; simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ n
  · have hAbs : Measurable (fun a : Y × (Fin n → ℝ × ℝ) =>
        |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|) := by
      simpa only [Real.norm_eq_abs] using
        (measurable_cjGaussianHorizontalDifference dclock c d hc hd k).norm
    simpa only [hk, true_and] using measurableSet_le measurable_const hAbs
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

/-- Conditional horizontal difference estimate on a measurable good
vertical-environment set. The full sampling law explicitly is a product. -/
theorem cjGaussianHorizontal_conditional_good_maximal {Y : Type*} [MeasurableSpace Y]
    {η : Measure Y} [IsProbabilityMeasure η] {n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hP : ∀ j, MemLp Prod.fst 2 (κ j)) (hG : ∀ j, MemLp Prod.snd 2 (κ j))
    (hMeanP : ∀ j, (∫ a, a.1 ∂κ j) = 0) (hMeanG : ∀ j, (∫ a, a.2 ∂κ j) = 0)
    (dclock M r e v : Fin n → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    (hM : ∀ j, 0 ≤ M j) (hr : ∀ j, 0 ≤ r j)
    (c d : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) (hd : ∀ j, Measurable (fun y => d y j))
    {A : Set Y} (hA : MeasurableSet A)
    (hCoeff : ∀ y ∈ A, ∀ j, |c y j| ≤ M j)
    (hDiff : ∀ y ∈ A, ∀ j, |c y j - d y j| ≤ r j)
    (hError : ∀ j, (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ j) ≤ e j)
    (hGaussian : ∀ j, (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ j) ≤ v j)
    {R : ℝ} (hR : 0 < R) :
    η.prod (Measure.pi κ) {a | a.1 ∈ A ∧ ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} ≤
      ENNReal.ofReal ((∑ j, 2 * dclock j * (M j ^ (2 : ℕ) * e j + r j ^ (2 : ℕ) * v j)) /
        R ^ (2 : ℕ)) := by
  apply cjHorizontal_product_good_bound ((hA.preimage measurable_fst).inter
    (measurableSet_cjGaussianHorizontalDifference_max dclock c d hc hd R))
  intro y
  change (Measure.pi κ) {z | y ∈ A ∧ ∃ k ≤ n,
    R ≤ |cjGaussianHorizontalDifference dclock (c y) (d y) k z|} ≤ _
  by_cases hy : y ∈ A
  · simp only [hy, true_and]
    exact cjGaussianHorizontal_difference_maximal κ hP hG hMeanP hMeanG
      dclock (c y) (d y) M r e v hClock hM hr (hCoeff y hy) (hDiff y hy) hError hGaussian hR
  · simp [hy]

/-- Removing the good-set indicator costs exactly the probability of the
bad vertical environment. -/
theorem cjGaussianHorizontal_conditional_difference_maximal {Y : Type*} [MeasurableSpace Y]
    {η : Measure Y} [IsProbabilityMeasure η] {n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hP : ∀ j, MemLp Prod.fst 2 (κ j)) (hG : ∀ j, MemLp Prod.snd 2 (κ j))
    (hMeanP : ∀ j, (∫ a, a.1 ∂κ j) = 0) (hMeanG : ∀ j, (∫ a, a.2 ∂κ j) = 0)
    (dclock M r e v : Fin n → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    (hM : ∀ j, 0 ≤ M j) (hr : ∀ j, 0 ≤ r j)
    (c d : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) (hd : ∀ j, Measurable (fun y => d y j))
    {A : Set Y} (hA : MeasurableSet A)
    (hCoeff : ∀ y ∈ A, ∀ j, |c y j| ≤ M j)
    (hDiff : ∀ y ∈ A, ∀ j, |c y j - d y j| ≤ r j)
    (hError : ∀ j, (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ j) ≤ e j)
    (hGaussian : ∀ j, (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ j) ≤ v j)
    {R : ℝ} (hR : 0 < R) :
    η.prod (Measure.pi κ) {a | ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} ≤
      η Aᶜ + ENNReal.ofReal ((∑ j, 2 * dclock j * (M j ^ (2 : ℕ) * e j + r j ^ (2 : ℕ) * v j)) /
        R ^ (2 : ℕ)) := by
  have hSub : {a : Y × (Fin n → ℝ × ℝ) | ∃ k ≤ n,
      R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} ⊆
      Prod.fst ⁻¹' Aᶜ ∪ {a | a.1 ∈ A ∧ ∃ k ≤ n,
        R ≤ |cjGaussianHorizontalDifference dclock (c a.1) (d a.1) k a.2|} := by
    intro a ha
    by_cases hy : a.1 ∈ A
    · exact Or.inr ⟨hy, ha⟩
    · exact Or.inl hy
  have hBad := (measurePreserving_fst (μ := η) (ν := Measure.pi κ)).measure_preimage
    hA.compl.nullMeasurableSet
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add (le_of_eq hBad)
      (cjGaussianHorizontal_conditional_good_maximal κ hP hG hMeanP hMeanG
        dclock M r e v hClock hM hr c d hc hd hA hCoeff hDiff hError hGaussian hR)))

end SineBetaMom

end
