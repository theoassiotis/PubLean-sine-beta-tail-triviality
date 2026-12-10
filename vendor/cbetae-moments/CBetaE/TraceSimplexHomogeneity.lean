/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceSimplexIntegral
public import CBetaE.SimplexRadialIntegral

/-! # Exact radial law for a positive Vandermonde cluster -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE

/-- Including the n-coordinate Jacobian gives the degree (n+1)^2 delta-1. -/
theorem traceSimplexIntegral_scale (ascending : Bool) (n : ℕ) (delta : ℝ) {s : ℝ} (hs : 0 < s) :
    traceSimplexIntegral ascending n delta s =
      ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) *
        traceSimplexIntegral ascending n delta 1 := by
  rw [traceSimplexIntegral, ← lintegral_indicator (isOpen_orderedTraceRegion ascending n s).measurableSet,
    lintegral_pi_dilate hs]
  have he : (fun u : Fin n → ℝ => (orderedTraceRegion ascending n s).indicator (traceSimplexKernel delta s) (s • u)) =
      fun u => ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - (n + 1 : ℕ))) *
        (orderedTraceRegion ascending n 1).indicator (traceSimplexKernel delta 1) u := by
    funext u
    by_cases hu : u ∈ orderedTraceRegion ascending n 1
    · rw [indicator_of_mem ((smul_mem_orderedTraceRegion_iff ascending hs u).mpr hu), indicator_of_mem hu]
      exact traceSimplexKernel_smul hs (orderedTraceRegion_subset_simplex ascending n 1 hu)
    · rw [indicator_of_notMem (by intro h; exact hu ((smul_mem_orderedTraceRegion_iff ascending hs u).mp h)),
        indicator_of_notMem hu, mul_zero]
  rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (isOpen_orderedTraceRegion ascending n 1).measurableSet, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_pos hs n).le]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1
  push_cast
  ring

/-- The two endpoint clusters on the balanced trace slice have a finite
positive angular constant and a single exact radial exponent. -/
theorem lintegral_traceSimplex_product (n : ℕ) {delta : ℝ} (hd : 0 < delta) (L : ℝ) :
    (∫⁻ s : ℝ in Ioo 0 L,
      traceSimplexIntegral true n delta s * traceSimplexIntegral false n delta s) =
      (traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1) *
        ∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2)) := by
  have hA : traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1 < ⊤ :=
    ENNReal.mul_lt_top (traceSimplexIntegral_lt_top true n hd) (traceSimplexIntegral_lt_top false n hd)
  rw [← lintegral_const_mul' _ _ hA.ne]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change traceSimplexIntegral true n delta s * traceSimplexIntegral false n delta s =
    (traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1) *
      ENNReal.ofReal (s ^ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2))
  rw [traceSimplexIntegral_scale true n delta hs.1, traceSimplexIntegral_scale false n delta hs.1]
  have hpow : ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) *
      ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) =
        ENNReal.ofReal (s ^ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le, ← Real.rpow_add hs.1]
    congr 2
    ring
  calc
    _ = (traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1) *
      (ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1)) *
        ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - 1))) := by ring
    _ = _ := by rw [hpow]

/-- This criterion includes equality at the critical value, where the radial
integral diverges logarithmically. -/
theorem lintegral_traceSimplex_product_lt_top_iff (n : ℕ) {delta L : ℝ}
    (hd : 0 < delta) (hL : 0 < L) :
    (∫⁻ s : ℝ in Ioo 0 L,
      traceSimplexIntegral true n delta s * traceSimplexIntegral false n delta s) < ⊤ ↔
        1 < 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta := by
  rw [lintegral_traceSimplex_product n hd L]
  have hA : traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1 < ⊤ :=
    ENNReal.mul_lt_top (traceSimplexIntegral_lt_top true n hd) (traceSimplexIntegral_lt_top false n hd)
  have hzero : traceSimplexIntegral true n delta 1 * traceSimplexIntegral false n delta 1 ≠ 0 :=
    mul_ne_zero (traceSimplexIntegral_pos true n hd).ne' (traceSimplexIntegral_pos false n hd).ne'
  constructor
  · intro h
    have hfin : (∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * delta - 2))) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
      · exact h.2
      · exact False.elim (hzero h)
      · rw [h]; exact ENNReal.zero_lt_top
    have hr := (lintegral_rpow_lt_top_iff hL).mp hfin
    linarith
  · intro h
    exact ENNReal.mul_lt_top hA ((lintegral_rpow_lt_top_iff hL).mpr (by linarith))

end CBetaE

end
