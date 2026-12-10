/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BalancedSliceWeight
public import CBetaE.MatchedConeCoordinates

/-! # Upper and lower comparisons with the critical equal-mass cone -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE

noncomputable def cornerUpperConstant (n : ℕ) (delta : ℝ) : ℝ :=
  ((((1 - 1 / 4 : ℝ) ^ (delta - 1)) ^ (n + 1)) ^ 2)

noncomputable def cornerLowerConstant (n : ℕ) (delta : ℝ) : ℝ :=
  (((1 - 2 * (1 / 4) : ℝ) ^ ((n + 1) * (n + 1))) ^ (2 * delta))

theorem cornerLowerConstant_pos (n : ℕ) (delta : ℝ) : 0 < cornerLowerConstant n delta :=
  Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _

theorem balancedCornerWeight_le_cone (n : ℕ) {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    (w : Fin n ⊕ Fin (n + 1) → ℝ) :
    balancedCornerWeight n delta (cornerSourceCoordinates n w) ≤
      ENNReal.ofReal (cornerUpperConstant n delta) * matchedConeWeight n delta (((n + 1 : ℕ) : ℝ) / 4) w := by
  unfold balancedCornerWeight
  rw [balancedMiddleRow_cornerCoordinates]
  dsimp only
  split_ifs with hz
  · have h := cornerRow_sourceCorner n hz.1 hz.2
    have hb := (selbergKernel_endpoint_bounds hd hd' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (traceRow (∑ i : Fin (n + 1), w (.inr i)) (fun i => w (.inl i))) (fun i => w (.inr i)) h.2.2.1 h.2.2.2).2
    rw [selbergKernel_cornerRow]
    change _ ≤ ENNReal.ofReal (cornerUpperConstant n delta) *
      (if (fun i => w (.inr i)) ∈ positiveOrderedCone false (n + 1) (((n + 1 : ℕ) : ℝ) / 4) ∧
        (fun i => w (.inl i)) ∈ orderedTraceRegion true n (∑ i, w (.inr i)) then _ else 0)
    rw [ite_eq_left ⟨h.2.1, h.1⟩]
    exact hb
  · exact bot_le

theorem cone_le_balancedSliceWeight (n : ℕ) {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    (w : Fin n ⊕ Fin (n + 1) → ℝ) :
    ENNReal.ofReal (cornerLowerConstant n delta) * matchedConeWeight n delta (1 / 4) w ≤
      balancedSliceWeight n delta (cornerSourceCoordinates n w) := by
  let u : Fin n → ℝ := fun i => w (.inl i)
  let v : Fin (n + 1) → ℝ := fun i => w (.inr i)
  change ENNReal.ofReal (cornerLowerConstant n delta) *
    (if v ∈ positiveOrderedCone false (n + 1) (1 / 4) ∧ u ∈ orderedTraceRegion true n (∑ i, v i) then
      traceSimplexKernel delta (∑ i, v i) u * clusterPowerKernel delta v else 0) ≤ _
  split_ifs with hc
  · have hz := cornerRow_mem_orderedUnitRegion n le_rfl hc.1 hc.2
    have hU (i : Fin (n + 1)) : 0 < traceRow (∑ j, v j) u i ∧ traceRow (∑ j, v j) u i ≤ 1 / 4 := by
      refine ⟨hc.2.1 i, ?_⟩
      have hb := Finset.single_le_sum (fun j _ => (hc.2.1 j).le) (Finset.mem_univ i)
      rw [sum_traceRow] at hb
      exact hb.trans hc.1.2.2.le
    have hV (i : Fin (n + 1)) : 0 < v i ∧ v i ≤ 1 / 4 :=
      ⟨hc.1.1 i, (Finset.single_le_sum (fun j _ => (hc.1.1 j).le) (Finset.mem_univ i)).trans hc.1.2.2.le⟩
    rw [balancedSliceWeight, balancedMiddleRow_cornerCoordinates, indicator_of_mem hz, selbergKernel_cornerRow]
    exact (selbergKernel_endpoint_bounds hd hd' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) (traceRow (∑ i, v i) u) v hU hV).1
  · rw [mul_zero]
    exact bot_le

theorem lintegral_balancedCornerWeight_le (n : ℕ) {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1) :
    (∫⁻ t, balancedCornerWeight n delta t) ≤ ENNReal.ofReal (cornerUpperConstant n delta) *
      matchedEndpointIntegral n delta (((n + 1 : ℕ) : ℝ) / 4) := by
  rw [lintegral_cornerSourceCoordinates n _ (measurable_balancedCornerWeight n delta)]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (cornerUpperConstant n delta) *
      matchedConeWeight n delta (((n + 1 : ℕ) : ℝ) / 4) w := lintegral_mono (balancedCornerWeight_le_cone n hd hd')
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_matchedConeWeight]

theorem lintegral_cone_le_balancedSliceWeight (n : ℕ) {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1) :
    ENNReal.ofReal (cornerLowerConstant n delta) * matchedEndpointIntegral n delta (1 / 4) ≤
      ∫⁻ t, balancedSliceWeight n delta t := by
  rw [lintegral_cornerSourceCoordinates n _ (measurable_balancedSliceWeight n delta)]
  calc
    _ = ∫⁻ w, ENNReal.ofReal (cornerLowerConstant n delta) * matchedConeWeight n delta (1 / 4) w := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_matchedConeWeight]
    _ ≤ _ := lintegral_mono (cone_le_balancedSliceWeight n hd hd')

end CBetaE

end
