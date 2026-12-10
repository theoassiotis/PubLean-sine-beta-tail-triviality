module

public import SineBetaMom.FiniteJacobiDiracTrace
public import SineBetaMom.DiracResolventKernel
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open Matrix Finset MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

/-- The actual finite step path, capped at its last positive-height cell.
The right endpoint is the terminal horizontal walk coordinate. -/
noncomputable def finiteJacobiDiracPath (γ : ℕ → ℂ) (N : ℕ) : DiracPath where
  x t := (finiteJacobiWalk γ (finiteJacobiCellIndex N t)).1
  y t := (finiteJacobiWalk γ (finiteJacobiCellIndex N t)).2
  endpoint := (finiteJacobiWalk γ N).1

theorem measurable_finiteJacobiCellIndex (N : ℕ) : Measurable (finiteJacobiCellIndex N) := by
  exact ((measurable_id.const_mul (N : ℝ)).nat_floor).min measurable_const

theorem measurable_finiteJacobiDiracPath_x (γ : ℕ → ℂ) (N : ℕ) :
    Measurable (finiteJacobiDiracPath γ N).x :=
  (measurable_of_countable (fun j => (finiteJacobiWalk γ j).1)).comp
    (measurable_finiteJacobiCellIndex N)

theorem measurable_finiteJacobiDiracPath_y (γ : ℕ → ℂ) (N : ℕ) :
    Measurable (finiteJacobiDiracPath γ N).y :=
  (measurable_of_countable (fun j => (finiteJacobiWalk γ j).2)).comp
    (measurable_finiteJacobiCellIndex N)

theorem finiteJacobiCellIndex_lt {N : ℕ} (hN : 0 < N) (t : ℝ) :
    finiteJacobiCellIndex N t < N :=
  (Nat.min_le_right _ _).trans_lt (by omega)

theorem finiteJacobiDiracPath_y_pos (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (t : ℝ) :
    0 < (finiteJacobiDiracPath γ N).y t := by
  apply finiteJacobiWalk_y_pos
  intro k hk
  apply hDisk
  have hi := finiteJacobiCellIndex_lt hN t
  omega

theorem finiteJacobiCellIndex_eq_of_mem_Ico {N k : ℕ} {t : ℝ} (hN : 0 < N)
    (hk : k < N) (ht : t ∈ Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    finiteJacobiCellIndex N t = k := by
  have hNR : 0 < (N : ℝ) := by positivity
  have hLeft : (k : ℝ) ≤ (N : ℝ) * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hNR).mp ht.1
  have hRight : (N : ℝ) * t < (k : ℝ) + 1 := by
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_add]
    exact (lt_div_iff₀ hNR).mp ht.2
  rw [finiteJacobiCellIndex, Nat.floor_eq_on_Ico k _ ⟨hLeft, hRight⟩,
    min_eq_left (by omega)]

theorem finiteJacobiDiracPath_eq_cell {N k : ℕ} (hN : 0 < N) (γ : ℕ → ℂ) (hk : k < N)
    {t : ℝ} (ht : t ∈ Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    (finiteJacobiDiracPath γ N).x t = (finiteJacobiWalk γ k).1 ∧
      (finiteJacobiDiracPath γ N).y t = (finiteJacobiWalk γ k).2 := by
  simp only [finiteJacobiDiracPath, finiteJacobiCellIndex_eq_of_mem_Ico hN hk ht, and_self]

theorem finiteJacobiCellIndex_eq_floor {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    finiteJacobiCellIndex N t = ⌊(N : ℝ) * t⌋₊ := by
  have hNR : 0 < (N : ℝ) := by positivity
  have hf : ⌊(N : ℝ) * t⌋₊ < N :=
    (Nat.floor_lt (mul_nonneg hNR.le ht.1)).2 (by nlinarith [ht.2])
  exact min_eq_left (by omega)

private theorem finiteJacobiCell_mem_Ico {N k : ℕ} (hN : 0 < N) (hk : k < N)
    {t : ℝ} (ht : t ∈ Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    t ∈ Ico (0 : ℝ) 1 := by
  have hNR : 0 < (N : ℝ) := by positivity
  refine ⟨(div_nonneg (Nat.cast_nonneg _) hNR.le).trans ht.1, ht.2.trans_le ?_⟩
  apply (div_le_one hNR).2
  exact_mod_cast hk

private theorem finiteJacobiCell_mem_own {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t ∈ Ico ((finiteJacobiCellIndex N t : ℝ) / N)
      (((finiteJacobiCellIndex N t + 1 : ℕ) : ℝ) / N) := by
  have hNR : 0 < (N : ℝ) := by positivity
  rw [finiteJacobiCellIndex_eq_floor hN ht]
  constructor
  · apply (div_le_iff₀ hNR).2
    simpa only [mul_comm t (N : ℝ)] using Nat.floor_le (mul_nonneg hNR.le ht.1)
  · apply (lt_div_iff₀ hNR).2
    simpa only [mul_comm t (N : ℝ)] using Nat.lt_succ_floor ((N : ℝ) * t)

private theorem finiteJacobiStep_indicator_eq {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    (Ico (0 : ℝ) 1).indicator (fun t => f (finiteJacobiCellIndex N t)) =
      fun t => ∑ j ∈ Finset.range N,
        (Ico ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)).indicator (fun _ => f j) t := by
  funext t
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    symm
    rw [Finset.sum_eq_single (finiteJacobiCellIndex N t)]
    · exact indicator_of_mem (finiteJacobiCell_mem_own hN ht) _
    · intro j hj hjne
      apply indicator_of_notMem
      intro htj
      have he := finiteJacobiCellIndex_eq_of_mem_Ico hN (Finset.mem_range.mp hj) htj
      exact hjne he.symm
    · intro hn
      exact (hn (Finset.mem_range.mpr (finiteJacobiCellIndex_lt hN t))).elim
  · rw [indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply indicator_of_notMem
    exact fun htj => ht (finiteJacobiCell_mem_Ico hN (Finset.mem_range.mp hj) htj)

/-- Exact integration of an arbitrary finite staircase against physical time. -/
theorem integral_finiteJacobiCellIndex_step {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    (∫ t, f (finiteJacobiCellIndex N t) ∂diracTimeVolume) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, f j := by
  have hNR : 0 < (N : ℝ) := by positivity
  have hInt (j : ℕ) : Integrable
      ((Ico ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)).indicator (fun _ : ℝ => f j)) volume :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  rw [diracTimeVolume, ← integral_indicator measurableSet_Ico,
    finiteJacobiStep_indicator_eq hN f, integral_finsetSum _ (fun j _ => hInt j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hLength : (((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N) = 1 / (N : ℝ) := by
    push_cast
    field_simp
    ring
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
    hLength, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integrable_finiteJacobiCellIndex_step {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    Integrable (fun t => f (finiteJacobiCellIndex N t)) diracTimeVolume := by
  change IntegrableOn (fun t => f (finiteJacobiCellIndex N t)) (Ico (0 : ℝ) 1) volume
  rw [← integrable_indicator_iff measurableSet_Ico,
    finiteJacobiStep_indicator_eq hN f]
  apply integrable_finsetSum
  intro j _
  exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

/-- The deterministic finite trace integral equals its exact Riemann sum;
there is no limiting or regularity assumption in this identity. -/
theorem integral_finiteJacobiDiracPath_trace {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ) :
    (∫ t, diracTraceIntegrand (finiteJacobiDiracPath γ N) t ∂diracTimeVolume) =
      finiteJacobiDiracTraceSum γ N := by
  exact integral_finiteJacobiCellIndex_step hN
    (fun j => ((finiteJacobiWalk γ j).1 - (finiteJacobiWalk γ N).1) /
      (2 * (finiteJacobiWalk γ j).2))

theorem integrable_finiteJacobiDiracPath_trace {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ) :
    Integrable (diracTraceIntegrand (finiteJacobiDiracPath γ N)) diracTimeVolume :=
  integrable_finiteJacobiCellIndex_step hN
    (fun j => ((finiteJacobiWalk γ j).1 - (finiteJacobiWalk γ N).1) /
      (2 * (finiteJacobiWalk γ j).2))

/-- The exact centering identity for the finite Jacobi secular function,
using Li--Valkó's trace-integral convention. -/
theorem deriv_finiteJacobiSecular_zero_eq_neg_traceIntegral (γ : ℕ → ℂ) {N : ℕ}
    (hN : 0 < N) (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) :
    deriv (finiteJacobiSecular γ N) 0 =
      -((∫ t, diracTraceIntegrand (finiteJacobiDiracPath γ N) t ∂diracTimeVolume : ℝ) : ℂ) := by
  rw [integral_finiteJacobiDiracPath_trace hN]
  exact deriv_finiteJacobiSecular_zero_eq_neg_traceSum γ hN hDisk

end SineBetaMom

end
