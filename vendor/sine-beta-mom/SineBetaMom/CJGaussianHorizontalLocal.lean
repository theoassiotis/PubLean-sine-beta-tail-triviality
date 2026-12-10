module

public import SineBetaMom.CJGaussianHorizontalWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The compact prefix retains the original independent full row, while
only safe selected coordinates enter the L² estimate. -/
theorem cjGaussianHorizontal_trimmed_weight_maximal {YEnv : Type*} [MeasurableSpace YEnv]
    {η : Measure YEnv} [IsProbabilityMeasure η] {m n : ℕ} {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hmn : m ≤ n)
    (dclock : Fin m → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    (hSafe : ∀ j : Fin m,
      1 / 2 < finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc + δ)
    {B q a e R : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (ha : 0 ≤ a) (hR : 0 < R)
    (Y Z step : YEnv → Fin m → ℝ)
    (hY : ∀ j, Measurable (fun y => Y y j)) (hZ : ∀ j, Measurable (fun y => Z y j))
    (hStep : ∀ j, Measurable (fun y => step y j))
    {A : Set YEnv} (hA : MeasurableSet A)
    (hYBound : ∀ y ∈ A, ∀ j, |Y y j| ≤ B)
    (hPrefix : ∀ y ∈ A, ∀ j, |Y y j - Z y j| ≤ q)
    (hStepBound : ∀ y ∈ A, ∀ j, |step y j - 1| ≤ a)
    (hError : ∀ j : Fin m, cjGaussianHorizontalCouplingError δ
      (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc) ≤ e) :
    η.prod (Measure.pi fun j : Fin n =>
      cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc))
      {v | ∃ k ≤ m, R ≤ |cjGaussianHorizontalDifference dclock
        (fun j => cjGaussianHorizontalTrueWeight (Y v.1 j) (step v.1 j)) (Z v.1) k
          (fun j => v.2 (cjGaussianHorizontalPrefixEmbedding hmn j))|} ≤
      η Aᶜ + ENNReal.ofReal
        (2 * ((B * (1 + a / 2)) ^ (2 : ℕ) * e + (q + B * a / 2) ^ (2 : ℕ)) *
          (∑ j, dclock j) / R ^ (2 : ℕ)) := by
  let κ (j : Fin n) := cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc)
  have hs (j : Fin n) : 0 < finiteVerblunskyShape β j.castSucc := by
    rw [finiteVerblunskyShape_castSucc]
    exact div_pos (mul_pos hβ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt))) (by norm_num)
  let _ (j : Fin n) := cjGaussianPearsonCoupling_isProbabilityMeasure hδ (hs j)
  let E : Set (YEnv × (Fin m → ℝ × ℝ)) :=
    {v | ∃ k ≤ m, R ≤ |cjGaussianHorizontalDifference dclock
      (fun j => cjGaussianHorizontalTrueWeight (Y v.1 j) (step v.1 j)) (Z v.1) k v.2|}
  have hE : MeasurableSet E := measurableSet_cjGaussianHorizontalDifference_max dclock
    (fun y j => cjGaussianHorizontalTrueWeight (Y y j) (step y j)) Z
    (fun j => by unfold cjGaussianHorizontalTrueWeight; fun_prop) hZ R
  have hMap := measurePreserving_cjGaussianHorizontal_select_product (η := η) κ
    (cjGaussianHorizontalPrefixEmbedding hmn)
  have hEvent := hMap.measure_preimage hE.nullMeasurableSet
  have hBound := cjGaussianHorizontal_coupled_weight_maximal (η := η) hδ
    (fun j => finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc)
    dclock (fun j => hs _) hSafe hClock hB hq ha hR Y Z step hY hZ hStep hA
    hYBound hPrefix hStepBound hError
  exact (le_of_eq hEvent).trans hBound

end SineBetaMom

end
