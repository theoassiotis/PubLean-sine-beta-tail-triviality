module

public import SineBetaMom.CJGaussianHorizontalConvergenceRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem measurableSet_cjGaussianHorizontalConvergence_path_tail (β δ : ℝ) (n K : ℕ) (ε : ℝ) :
    MeasurableSet {p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) | ∃ k ≤ K,
      ε ≤ |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|} := by
  have hC (j : Fin n) : Measurable (fun v : Fin n → ℝ × ℝ => cjGaussianTrueWeight β v j) := by
    have hStep : Measurable (fun v : Fin n → ℝ × ℝ =>
        cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1) := by
      unfold cjGaussianVerticalUnscale
      fun_prop
    exact ((measurable_cjGaussianHorizontalConvergence_trueHeight β n j.val).mul
      (hStep.const_add 1)).div_const 2
  have hDiff (k : ℕ) : Measurable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k) := by
    simpa only [cjGaussianHorizontalDifference_eq_path_sub] using
      measurable_cjGaussianHorizontalDifference (cjGaussianDiskClock β)
        (cjGaussianTrueWeight β) (fun v j => cjGaussianIdealHeight β δ v j.val)
        hC (fun j => measurable_cjGaussianHorizontalConvergence_idealHeight β δ n j.val) k
  have hSet : {p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) | ∃ k ≤ K,
      ε ≤ |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|} =
      ⋃ k : ℕ, {p | k ≤ K ∧
        ε ≤ |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|} := by
    ext p
    simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ K
  · have hAbs : Measurable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|) := by
      simpa only [Real.norm_eq_abs] using (hDiff k).norm
    simpa only [hk, true_and] using measurableSet_le measurable_const hAbs
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

/-- Direct auxiliary-row consumer: the independent terminal Pearson variable
is integrated out exactly, leaving the same compact horizontal convergence. -/
theorem tendsto_measure_cjGaussianHorizontalConvergence_aux {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1)
    (hPrefix : ∀ q : ℝ, 0 < q → Tendsto (fun n =>
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T,
          q ≤ |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|}) atTop (𝓝 0))
    (hStep : ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ j : Fin n, j.val < finiteJacobiCellIndex (n+1) T ∧
          a ≤ |cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1 - 1|}) atTop (𝓝 0))
    (hTight : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T, B < |cjGaussianTrueHeight β v k|} ≤ ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => cjGaussianRowAuxLaw β δ n
      {p | ∃ k ≤ finiteJacobiCellIndex (n+1) T,
        ε ≤ |cjGaussianTrueHorizontal β p.1.1 p.1.2 k - cjGaussianIdealHorizontal β δ p.1.1 p.1.2 k|})
      atTop (𝓝 0) := by
  have hRows := tendsto_measure_cjGaussianHorizontalConvergence_rows hβ hδ hT₀ hT
    hPrefix hStep hTight hε
  apply hRows.congr
  intro n
  let _ := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ δ + 1 by linarith)
  have hMap : MeasurePreserving Prod.fst (cjGaussianRowAuxLaw β δ n)
      (cjGaussianHorizontalConvergencePairLaw β δ n) := measurePreserving_fst
  have hEvent := hMap.measure_preimage
    (measurableSet_cjGaussianHorizontalConvergence_path_tail β δ n
      (finiteJacobiCellIndex (n+1) T) ε).nullMeasurableSet
  simpa only [Set.preimage_setOf_eq] using hEvent.symm

end SineBetaMom

end
