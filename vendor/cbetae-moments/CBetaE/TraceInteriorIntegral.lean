/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TracePivotSwap
public import CBetaE.EndpointProductIntegral
public import CBetaE.Lemma35
public import CBetaE.VandermondeBounds

/-! # Integrability of every trace-slice face with an interior coordinate -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

def strictUnitCube (m : ℕ) : Set (Fin m → ℝ) := {z | ∀ i, 0 < z i ∧ z i < 1}

noncomputable def traceInteriorWeight {n : ℕ} (s delta eps : ℝ) (j : Fin (n + 1)) (t : Fin n → ℝ) : ℝ≥0∞ :=
  if traceRow s t ∈ strictUnitCube (n + 1) ∧ eps ≤ traceRow s t j ∧ traceRow s t j ≤ 1 - eps then
    selbergKernel delta delta delta (traceRow s t) else 0

theorem measurable_traceInteriorWeight (n : ℕ) (s delta eps : ℝ) (j : Fin (n + 1)) :
    Measurable (traceInteriorWeight s delta eps j) := by
  have hr : Measurable (fun t : Fin n → ℝ => traceRow s t) :=
    (measurable_traceRow n).comp (measurable_const.prodMk measurable_id)
  have hunit : MeasurableSet (strictUnitCube (n + 1)) := by
    simp only [strictUnitCube, Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)
  unfold traceInteriorWeight
  apply Measurable.ite ((hunit.preimage hr).inter
    ((measurableSet_le measurable_const ((measurable_pi_apply j).comp hr)).inter
      (measurableSet_le ((measurable_pi_apply j).comp hr) measurable_const)))
  · unfold selbergKernel selbergEndpointProduct absoluteVandermonde
    fun_prop
  · exact measurable_const

theorem selbergKernel_le_endpointProduct {m : ℕ} {delta : ℝ} (hd : 0 < delta) {z : Fin m → ℝ}
    (hz : z ∈ strictUnitCube m) :
    selbergKernel delta delta delta z ≤ ENNReal.ofReal (selbergEndpointProduct delta delta z) := by
  apply ENNReal.ofReal_le_ofReal
  change (absoluteVandermonde z) ^ (2 * delta) * selbergEndpointProduct delta delta z ≤ _
  have hP : 0 ≤ selbergEndpointProduct delta delta z := Finset.prod_nonneg fun i _ =>
    mul_nonneg (Real.rpow_pos_of_pos (hz i).1 _).le (Real.rpow_pos_of_pos (sub_pos.mpr (hz i).2) _).le
  exact (mul_le_mul_of_nonneg_right (absoluteVandermonde_rpow_le_one z
    (fun i => ⟨(hz i).1.le, (hz i).2.le⟩) hd.le) hP).trans_eq (one_mul _)

theorem endpointProduct_trace_le {n : ℕ} {delta eps s : ℝ} (hd : delta ≤ 1) (he : 0 < eps)
    {t : Fin n → ℝ} (ht : traceRow s t ∈ strictUnitCube (n + 1))
    (h₀ : eps ≤ traceRow s t 0) (h₁ : traceRow s t 0 ≤ 1 - eps) :
    ENNReal.ofReal (selbergEndpointProduct delta delta (traceRow s t)) ≤
      ENNReal.ofReal ((eps * eps) ^ (delta - 1)) * unitBetaProduct delta t := by
  have ht' (i : Fin n) : 0 < t i ∧ t i < 1 := ht i.succ
  have hprod : unitBetaProduct delta t = ENNReal.ofReal
      (∏ i : Fin n, (t i) ^ (delta - 1) * (1 - t i) ^ (delta - 1)) := by
    have hi (i : Fin n) : t i ∈ Set.Ioo (0 : ℝ) 1 := ht' i
    unfold unitBetaProduct
    simp_rw [unitBetaKernel, indicator_of_mem (hi _)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (Real.rpow_pos_of_pos (ht' i).1 _).le (Real.rpow_pos_of_pos (sub_pos.mpr (ht' i).2) _).le)]
  rw [hprod, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (mul_pos he he) _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [selbergEndpointProduct, Fin.prod_univ_succ]
  simp only [traceRow_succ]
  exact mul_le_mul_of_nonneg_right (endpoint_power_le hd he h₀ h₁)
    (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_pos_of_pos (ht' i).1 _).le
      (Real.rpow_pos_of_pos (sub_pos.mpr (ht' i).2) _).le)

theorem traceInteriorWeight_zero_le {n : ℕ} {s delta eps : ℝ}
    (hd : 0 < delta) (hd' : delta ≤ 1) (he : 0 < eps) (t : Fin n → ℝ) :
    traceInteriorWeight s delta eps 0 t ≤
      ENNReal.ofReal ((eps * eps) ^ (delta - 1)) * unitBetaProduct delta t := by
  unfold traceInteriorWeight
  split_ifs with ht
  · exact (selbergKernel_le_endpointProduct hd ht.1).trans (endpointProduct_trace_le hd' he ht.1 ht.2.1 ht.2.2)
  · exact bot_le

theorem traceInteriorWeight_swap_le {n : ℕ} {s delta eps : ℝ}
    (hd : 0 < delta) (hd' : delta ≤ 1) (he : 0 < eps) (j : Fin n) (t : Fin n → ℝ) :
    traceInteriorWeight s delta eps j.succ (tracePivotSwap s j t) ≤
      ENNReal.ofReal ((eps * eps) ^ (delta - 1)) * unitBetaProduct delta t := by
  unfold traceInteriorWeight
  split_ifs with ht
  · have hrow := traceRow_pivotSwap s j t
    have hunit : traceRow s t ∈ strictUnitCube (n + 1) := by
      intro i
      have h := ht.1 (Equiv.swap 0 j.succ i)
      rw [hrow] at h
      simpa only [Equiv.swap_apply_self] using h
    have hj : traceRow s (tracePivotSwap s j t) j.succ = traceRow s t 0 := by
      rw [hrow]
      change traceRow s t (Equiv.swap 0 j.succ j.succ) = _
      rw [Equiv.swap_apply_right]
    have hP : selbergEndpointProduct delta delta (traceRow s (tracePivotSwap s j t)) =
        selbergEndpointProduct delta delta (traceRow s t) := by
      rw [hrow]
      exact _root_.Equiv.prod_comp (Equiv.swap 0 j.succ) (fun i => (traceRow s t i) ^ (delta - 1) * (1 - traceRow s t i) ^ (delta - 1))
    calc
      _ ≤ ENNReal.ofReal (selbergEndpointProduct delta delta (traceRow s (tracePivotSwap s j t))) :=
        selbergKernel_le_endpointProduct hd ht.1
      _ = ENNReal.ofReal (selbergEndpointProduct delta delta (traceRow s t)) := by rw [hP]
      _ ≤ _ := endpointProduct_trace_le hd' he hunit (by rw [← hj]; exact ht.2.1) (by rw [← hj]; exact ht.2.2)
  · exact bot_le

/-- Every boundary face with an entry bounded away from 0 and 1 is integrable,
even when any number of the remaining coordinates reaches endpoints. -/
theorem lintegral_traceInteriorWeight_lt_top (n : ℕ) (s : ℝ) {delta eps : ℝ}
    (hd : 0 < delta) (hd' : delta ≤ 1) (he : 0 < eps) (j : Fin (n + 1)) :
    (∫⁻ t, traceInteriorWeight s delta eps j t) < ⊤ := by
  have hfin : (∫⁻ t : Fin n → ℝ, ENNReal.ofReal ((eps * eps) ^ (delta - 1)) * unitBetaProduct delta t) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_unitBetaProduct_lt_top n hd)
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (lintegral_mono (traceInteriorWeight_zero_le hd hd' he)).trans_lt hfin
  · rw [← lintegral_tracePivotSwap s k _ (measurable_traceInteriorWeight n s delta eps k.succ)]
    exact (lintegral_mono (traceInteriorWeight_swap_le hd hd' he k)).trans_lt hfin

end CBetaE

end
