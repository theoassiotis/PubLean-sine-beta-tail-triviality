/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CornerRowGeometry
public import CBetaE.TraceInteriorIntegral

/-! # Source middle-row weights and their regular-chart covering -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE
open CBetaE.Continuous

noncomputable def balancedSliceWeight (n : ℕ) (delta : ℝ) (t : Fin (2 * (n + 1) - 1) → ℝ) : ℝ≥0∞ :=
  (orderedUnitRegion (2 * (n + 1))).indicator (selbergKernel delta delta delta)
    (balancedMiddleRow (by omega : 0 < n + 1) t)

noncomputable def balancedCornerWeight (n : ℕ) (delta : ℝ) (t : Fin (2 * (n + 1) - 1) → ℝ) : ℝ≥0∞ :=
  let z := balancedMiddleRow (by omega : 0 < n + 1) t
  if z ∈ orderedUnitRegion (2 * (n + 1)) ∧ inBalancedCorner n z then selbergKernel delta delta delta z else 0

theorem measurable_selbergKernel (m : ℕ) (a b c : ℝ) : Measurable (@selbergKernel m a b c) := by
  unfold selbergKernel selbergEndpointProduct absoluteVandermonde
  fun_prop

theorem measurable_balancedSliceWeight (n : ℕ) (delta : ℝ) : Measurable (balancedSliceWeight n delta) :=
  ((measurable_selbergKernel _ delta delta delta).indicator (isOpen_orderedUnitRegion _).measurableSet).comp
    (measurable_balancedMiddleRow (by omega : 0 < n + 1))

theorem measurable_balancedCornerWeight (n : ℕ) (delta : ℝ) : Measurable (balancedCornerWeight n delta) := by
  have hz := measurable_balancedMiddleRow (by omega : 0 < n + 1)
  have hC : MeasurableSet {t : Fin (2 * (n + 1) - 1) → ℝ |
      inBalancedCorner n (balancedMiddleRow (by omega) t)} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply (middleLeftIndex n)).comp hz)).inter
      (measurableSet_lt ((measurable_pi_apply (middleRightIndex n)).comp hz) measurable_const)
  exact Measurable.ite (((isOpen_orderedUnitRegion _).measurableSet.preimage hz).inter hC)
    ((measurable_selbergKernel _ delta delta delta).comp hz) measurable_const

theorem traceRow_balancedMiddleRow {q : ℕ} (hq : 0 < q) (t : Fin (2 * q - 1) → ℝ) :
    (fun i : Fin ((2 * q - 1) + 1) => balancedMiddleRow hq t (Fin.cast (by omega) i)) = traceRow (q : ℝ) t := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [traceRow, balancedMiddleRow]
  · have hj : (j.val + 1 : ℕ) ≠ 0 := by omega
    simp only [traceRow_succ, balancedMiddleRow, Fin.val_cast, Fin.val_succ, dite_eq_right hj,
      Nat.add_sub_cancel]

/-- Rewriting the source chart as a first-coordinate trace chart changes no
free variable and introduces no factor. -/
theorem source_traceInterior_eq {q : ℕ} (hq : 0 < q) (delta eps : ℝ)
    (t : Fin (2 * q - 1) → ℝ) (j : Fin (2 * q))
    (hz : balancedMiddleRow hq t ∈ orderedUnitRegion (2 * q))
    (hj : eps ≤ balancedMiddleRow hq t j ∧ balancedMiddleRow hq t j ≤ 1 - eps) :
    traceInteriorWeight (q : ℝ) delta eps (Fin.cast (by omega) j) t =
      selbergKernel delta delta delta (balancedMiddleRow hq t) := by
  let h : (2 * q - 1) + 1 = 2 * q := by omega
  have hr := traceRow_balancedMiddleRow hq t
  have hunit : traceRow (q : ℝ) t ∈ strictUnitCube ((2 * q - 1) + 1) := by
    rw [← hr]
    intro i
    exact hz.2 (Fin.cast h i)
  have he : traceRow (q : ℝ) t (Fin.cast h.symm j) = balancedMiddleRow hq t j := by
    rw [← hr]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  have hkernel := selbergKernel_fin_cast h delta (balancedMiddleRow hq t)
  rw [hr] at hkernel
  unfold traceInteriorWeight
  rw [ite_eq_left ⟨hunit, by rw [he]; exact hj.1, by rw [he]; exact hj.2⟩, hkernel]

theorem balancedSliceWeight_cover (n : ℕ) (delta : ℝ) (t : Fin (2 * (n + 1) - 1) → ℝ) :
    balancedSliceWeight n delta t ≤ balancedCornerWeight n delta t +
      traceInteriorWeight ((n + 1 : ℕ) : ℝ) delta (regularSliceMargin n)
        (Fin.cast (by omega) (middleLeftIndex n)) t +
      traceInteriorWeight ((n + 1 : ℕ) : ℝ) delta (regularSliceMargin n)
        (Fin.cast (by omega) (middleRightIndex n)) t := by
  let z := balancedMiddleRow (by omega : 0 < n + 1) t
  by_cases hz : z ∈ orderedUnitRegion (2 * (n + 1))
  · rw [balancedSliceWeight, indicator_of_mem hz]
    have hzC : z ∈ closedOrderedUnitRegion (2 * (n + 1)) :=
      ⟨hz.1.antitone, fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩⟩
    rcases balanced_regular_or_corner n hzC (balancedMiddleRow_sum (by omega) t) with hc | hL | hR
    · have he : balancedCornerWeight n delta t = selbergKernel delta delta delta z := by
        unfold balancedCornerWeight
        rw [ite_eq_left ⟨hz, hc⟩]
      rw [he]
      exact le_add_of_le_left (le_add_of_nonneg_right bot_le)
    · rw [source_traceInterior_eq (by omega : 0 < n + 1) delta (regularSliceMargin n) t (middleLeftIndex n) hz hL]
      exact le_add_of_le_left (le_add_of_nonneg_left bot_le)
    · rw [source_traceInterior_eq (by omega : 0 < n + 1) delta (regularSliceMargin n) t (middleRightIndex n) hz hR]
      exact le_add_of_nonneg_left bot_le
  · rw [balancedSliceWeight, indicator_of_notMem hz]
    exact bot_le

end CBetaE

end
