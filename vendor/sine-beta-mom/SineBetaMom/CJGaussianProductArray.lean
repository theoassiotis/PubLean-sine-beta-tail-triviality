module

public import SineBetaMom.CJGaussianProductCompactPrefix
public import SineBetaMom.CJGaussianPathIdentities

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem measurePreserving_cjGaussianAuxVertical {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun p : CJGaussianRowAux n => p.1.1) (cjGaussianRowAuxLaw β δ n)
      (Measure.pi fun j : Fin n => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)) := by
  let (j : Fin n) : IsProbabilityMeasure
      (cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc)) :=
    cjGaussianPearsonCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  unfold cjGaussianRowAuxLaw
  exact measurePreserving_fst.comp measurePreserving_fst

theorem measurableSet_cjGaussianHeight_sub_max {β δ ε : ℝ} (n m : ℕ) :
    MeasurableSet {v : Fin n → ℝ × ℝ | ∃ k ≤ m, ε ≤
      |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|} := by
  let a (j : Fin n) (z : ℝ × ℝ) :=
    cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) z.1
  let b (j : Fin n) (z : ℝ × ℝ) :=
    Real.exp (Real.sqrt (cjGaussianDiskClock β j) * z.2 - (δ+1/2) * cjGaussianDiskClock β j)
  exact measurableSet_cjGaussianPairedProduct_sub_max (a := a) (b := b)
    (fun j => by dsimp [a,cjGaussianVerticalUnscale]; fun_prop) (fun j => by dsimp [b]; fun_prop) ε

/-- The compact-prefix comparison on the exact vertical marginal. -/
theorem tendsto_measure_cjGaussianTrueHeight_sub_max
    {β δ T ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 < ε) :
    Tendsto (fun n =>
      (Measure.pi (fun j : Fin n => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)))
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T, ε ≤
          |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|}) atTop (𝓝 0) :=
  tendsto_measure_cjGaussianVerticalPrefixProducts_compact_sub_max hβ hδ hT₀ hT hε

/-- The compact-prefix vertical comparison on the common array law. -/
theorem tendsto_measure_cjGaussianArrayHeight_sub_max
    {β δ T ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 < ε)
    {μB μW : Measure OneSidedRealPath} (C : CJGaussianArrayLaw β δ μB μW) :
    Tendsto (fun n => C.law {p | ∃ k ≤ finiteJacobiCellIndex (n+1) T, ε ≤
      |cjGaussianTrueHeight β (p.1.2 n).1.1 k - cjGaussianIdealHeight β δ (p.1.2 n).1.1 k|})
      atTop (𝓝 0) := by
  apply (tendsto_measure_cjGaussianTrueHeight_sub_max hβ hδ hT₀ hT hε).congr
  intro n
  let m := finiteJacobiCellIndex (n+1) T
  have hLaw := (measurePreserving_cjGaussianAuxVertical hβ hδ n).comp (C.auxiliaryLaw n)
  have hA : MeasurableSet {v : Fin n → ℝ × ℝ | ∃ k ≤ m, ε ≤
        |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|} :=
    measurableSet_cjGaussianHeight_sub_max n m
  exact (hLaw.measure_preimage hA.nullMeasurableSet).symm

end SineBetaMom

end
