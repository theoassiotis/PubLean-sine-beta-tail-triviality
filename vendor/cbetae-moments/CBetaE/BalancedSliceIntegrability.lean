/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BalancedCornerBounds

/-! # Exact integrability threshold on the balanced trace slice -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE

/-- Necessity includes the critical equality: the positive angular constant
cannot remove the logarithmic radial divergence. -/
theorem balancedSlice_finite_implies_threshold (n : ℕ) {delta : ℝ}
    (hd : 0 < delta) (hd' : delta ≤ 1) (hfin : (∫⁻ t, balancedSliceWeight n delta t) < ⊤) :
    1 < 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta := by
  have hprod := (lintegral_cone_le_balancedSliceWeight n hd hd').trans_lt hfin
  have hzero : ENNReal.ofReal (cornerLowerConstant n delta) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (cornerLowerConstant_pos n delta)).ne'
  have hcone : matchedEndpointIntegral n delta (1 / 4) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hprod with h | h | h
    · exact h.2
    · exact False.elim (hzero h)
    · rw [h]; exact ENNReal.zero_lt_top
  exact (matchedEndpointIntegral_lt_top_iff n hd (by norm_num : (0 : ℝ) < 1 / 4)).mp hcone

/-- Sufficiency accounts for the critical corner and both regular charts,
including every lower-dimensional endpoint stratum. -/
theorem balancedSlice_finite_of_threshold (n : ℕ) {delta : ℝ}
    (hd : 0 < delta) (hd' : delta ≤ 1) (hthreshold : 1 < 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta) :
    (∫⁻ t, balancedSliceWeight n delta t) < ⊤ := by
  have hcorner : (∫⁻ t, balancedCornerWeight n delta t) < ⊤ := by
    apply (lintegral_balancedCornerWeight_le n hd hd').trans_lt
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact (matchedEndpointIntegral_lt_top_iff n hd (by positivity)).mpr hthreshold
  let jL : Fin ((2 * (n + 1) - 1) + 1) := Fin.cast (by omega) (middleLeftIndex n)
  let jR : Fin ((2 * (n + 1) - 1) + 1) := Fin.cast (by omega) (middleRightIndex n)
  let fL := traceInteriorWeight ((n + 1 : ℕ) : ℝ) delta (regularSliceMargin n) jL
  let fR := traceInteriorWeight ((n + 1 : ℕ) : ℝ) delta (regularSliceMargin n) jR
  have hL : (∫⁻ t, fL t) < ⊤ :=
    lintegral_traceInteriorWeight_lt_top _ _ hd hd' (regularSliceMargin_pos n) jL
  have hR : (∫⁻ t, fR t) < ⊤ :=
    lintegral_traceInteriorWeight_lt_top _ _ hd hd' (regularSliceMargin_pos n) jR
  have hmL : Measurable fL := measurable_traceInteriorWeight _ _ _ _ jL
  have hcover : ∀ t, balancedSliceWeight n delta t ≤ (balancedCornerWeight n delta t + fL t) + fR t :=
    balancedSliceWeight_cover n delta
  calc
    _ ≤ ∫⁻ t, (balancedCornerWeight n delta t + fL t) + fR t := lintegral_mono hcover
    _ = ((∫⁻ t, balancedCornerWeight n delta t) + ∫⁻ t, fL t) + ∫⁻ t, fR t := by
      have hmCL : Measurable (fun t : Fin (2 * (n + 1) - 1) → ℝ => balancedCornerWeight n delta t + fL t) :=
        (measurable_balancedCornerWeight n delta).add hmL
      rw [lintegral_add_left hmCL, lintegral_add_left (measurable_balancedCornerWeight n delta)]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hcorner, hL⟩, hR⟩

theorem balancedSlice_finite_iff (n : ℕ) {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1) :
    (∫⁻ t, balancedSliceWeight n delta t) < ⊤ ↔ 1 < 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta :=
  ⟨balancedSlice_finite_implies_threshold n hd hd', balancedSlice_finite_of_threshold n hd hd'⟩

end CBetaE

end
