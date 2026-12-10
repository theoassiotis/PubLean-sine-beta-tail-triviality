/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OrderedConeIntegral
public import CBetaE.SelbergTonelli

/-! # Two endpoint clusters with equal total distance from their endpoints -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

noncomputable def matchedEndpointIntegral (n : ℕ) (delta L : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in positiveOrderedCone false (n + 1) L,
    traceSimplexIntegral true n delta (∑ i, v i) * clusterPowerKernel delta v

/-- Exact radial reduction for the critical corner. This handles angular
collisions and all nested endpoint subclusters through finite Dirichlet bounds. -/
theorem matchedEndpointIntegral_eq (n : ℕ) {delta : ℝ} (hd : 0 < delta) (L : ℝ) :
    matchedEndpointIntegral n delta L =
      (traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1) *
        ∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2)) := by
  have hA := traceSimplexIntegral_lt_top true n hd
  calc
    _ = traceSimplexIntegral true n delta 1 *
        ∫⁻ v in positiveOrderedCone false (n + 1) L, clusterPowerKernel delta v *
          ENNReal.ofReal ((∑ i, v i) ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) := by
      rw [← lintegral_const_mul' _ _ hA.ne]
      apply setLIntegral_congr_fun (isOpen_positiveOrderedCone false (n + 1) L).measurableSet
      intro v hv
      have hs : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv.1 i) Finset.univ_nonempty
      change traceSimplexIntegral true n delta (∑ i, v i) * clusterPowerKernel delta v = _
      rw [traceSimplexIntegral_scale true n delta hs]
      ring
    _ = _ := by
      rw [lintegral_positiveOrderedCone false n hd]
      have hexp : ((n + 1 : ℕ) : ℝ) ^ 2 * delta + (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1) - 1 =
          2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2 := by ring
      rw [hexp]
      exact (mul_assoc _ _ _).symm

theorem matchedEndpointIntegral_lt_top_iff (n : ℕ) {delta L : ℝ} (hd : 0 < delta) (hL : 0 < L) :
    matchedEndpointIntegral n delta L < ⊤ ↔ 1 < 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta := by
  rw [matchedEndpointIntegral_eq n hd]
  rw [← lintegral_traceSimplex_product n hd]
  exact lintegral_traceSimplex_product_lt_top_iff n hd hL

end CBetaE

end
