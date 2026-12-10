module

public import SineBetaMom.CJGaussianCompactControl
public import SineBetaMom.CJGaussianHorizontalConvergenceAux
public import SineBetaMom.CJGaussianJumpBound
public import SineBetaMom.CJGaussianProductTightness

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SineBetaMom

private theorem tendsto_measure_cjGaussianCompactJump {β δ T a : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1) (ha : 0 < a) :
    Tendsto (fun n => cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ j : Fin n, j.val < finiteJacobiCellIndex (n+1) T ∧
          a ≤ |cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1 - 1|}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases hTop : η = ∞
  · rw [hTop]
    exact Eventually.of_forall fun _ => le_top
  have hηR := ENNReal.toReal_pos hη.ne' hTop
  filter_upwards [eventually_cjGaussianVertical_physical_bulk_jump_probability_lt hβ hδ hT ha hηR] with n hn
  have hK := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.succ_pos n) T)
  have hKR := (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  have h := (hn _ hK hKR).le
  rw [ENNReal.ofReal_toReal hTop] at h
  simpa only [cjGaussianHorizontalConvergenceVerticalLaw, cjGaussianVerticalUnscale,
    cjGaussianVerticalJump, add_sub_cancel_left] using h

theorem tendstoInMeasure_cjGaussianVerticalPrefixError {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1)
    {μB μW : Measure OneSidedRealPath} (C : CJGaussianArrayLaw β δ μB μW) :
    TendstoInMeasure C.law (cjGaussianVerticalPrefixError β δ T) atTop (fun _ => 0) := by
  unfold cjGaussianVerticalPrefixError
  rw [tendstoInMeasure_cjGaussianPrefixAbs_zero_iff]
  intro ε hε
  exact tendsto_measure_cjGaussianArrayHeight_sub_max hβ hδ hT₀ hT hε C

theorem tendstoInMeasure_cjGaussianHorizontalPrefixError {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1)
    {μB μW : Measure OneSidedRealPath} (C : CJGaussianArrayLaw β δ μB μW) :
    TendstoInMeasure C.law (cjGaussianHorizontalPrefixError β δ T) atTop (fun _ => 0) := by
  unfold cjGaussianHorizontalPrefixError
  rw [tendstoInMeasure_cjGaussianPrefixAbs_zero_iff]
  intro ε hε
  have h := tendsto_measure_cjGaussianHorizontalConvergence_aux hβ hδ hT₀ hT
    (fun _ hq => tendsto_measure_cjGaussianTrueHeight_sub_max hβ hδ hT₀ hT hq)
    (fun _ ha => tendsto_measure_cjGaussianCompactJump hβ hδ hT₀ hT ha)
    (fun _ hη => eventually_measure_cjGaussianTrueHeight_compact_large_le hβ hδ hT₀ hT hη) hε
  apply h.congr
  intro n
  exact ((C.auxiliaryLaw n).measure_preimage
    ((measurableSet_cjGaussianHorizontalConvergence_path_tail β δ n
      (finiteJacobiCellIndex (n+1) T) ε).preimage measurable_fst).nullMeasurableSet).symm

end SineBetaMom

end
