/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergTonelli
public import CBetaE.OrbitalBranchingIntegral

/-! # Selberg's ordered integral and Anderson's nonnegative double kernel -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

noncomputable def selbergEndpointProduct {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, (x i) ^ (a - 1) * (1 - x i) ^ (b - 1)

noncomputable def selbergKernel {n : ℕ} (a b c : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((absoluteVandermonde x) ^ (2 * c) * selbergEndpointProduct a b x)

/-- Ordered Selberg integral; no factorial factor is included. -/
noncomputable def orderedSelbergIntegral (n : ℕ) (a b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in orderedUnitRegion n, selbergKernel a b c x

noncomputable def selbergDoubleKernel {n : ℕ} (a b c : ℝ)
    (z : Fin n → ℝ) (y : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (absoluteVandermonde z * absoluteVandermonde y *
    selbergEndpointProduct a b y * dixonCrossProduct y (fun _ => c) z)

theorem selbergEndpointProduct_pos {n : ℕ} (a b : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ orderedUnitRegion n) : 0 < selbergEndpointProduct a b x :=
  Finset.prod_pos fun i _ => mul_pos (Real.rpow_pos_of_pos (hx.2 i).1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr (hx.2 i).2) _)

theorem measurable_selbergDoubleKernel {n : ℕ} (a b c : ℝ) :
    Measurable (Function.uncurry (@selbergDoubleKernel n a b c)) := by
  unfold selbergDoubleKernel absoluteVandermonde selbergEndpointProduct dixonCrossProduct Function.uncurry
  fun_prop

/-- First integration order: the lower row contributes an equal-parameter
Dixon-Anderson integral. -/
theorem lintegral_selbergDoubleKernel_lower {n : ℕ} (a b : ℝ) {c : ℝ} (hc : 0 < c)
    {y : Fin (n + 1) → ℝ} (hy : y ∈ orderedUnitRegion (n + 1)) :
    (∫⁻ z in interlacingBox y, selbergDoubleKernel a b c z y) =
      ENNReal.ofReal (Real.Gamma c ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * c)) * selbergKernel a b c y := by
  have hY := absoluteVandermonde_pos hy.1.injective
  have hE := selbergEndpointProduct_pos a b hy
  have hΓ : 0 < Real.Gamma c ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * c) :=
    div_pos (pow_pos (Real.Gamma_pos_of_pos hc) _) (Real.Gamma_pos_of_pos (by positivity))
  have he : (∫⁻ z in interlacingBox y, selbergDoubleKernel a b c z y) =
      ENNReal.ofReal (absoluteVandermonde y * selbergEndpointProduct a b y) *
        ∫⁻ z in interlacingBox y, ENNReal.ofReal (absoluteVandermonde z * dixonCrossProduct y (fun _ => c) z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun (isOpen_interlacingBox y).measurableSet
    intro z _
    change ENNReal.ofReal (absoluteVandermonde z * absoluteVandermonde y *
      selbergEndpointProduct a b y * dixonCrossProduct y (fun _ => c) z) =
      ENNReal.ofReal (absoluteVandermonde y * selbergEndpointProduct a b y) *
        ENNReal.ofReal (absoluteVandermonde z * dixonCrossProduct y (fun _ => c) z)
    rw [← ENNReal.ofReal_mul (mul_pos hY hE).le]
    congr 1
    ring
  rw [he, lintegral_dixon_anderson hy.1 (fun _ => c) (fun _ => hc), dixonUpperProduct_const,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_mul (mul_pos hY hE).le, selbergKernel,
    ← ENNReal.ofReal_mul hΓ.le]
  apply congrArg ENNReal.ofReal
  have hp : absoluteVandermonde y * (absoluteVandermonde y) ^ (2 * c - 1) =
      (absoluteVandermonde y) ^ (2 * c) := by
    calc
      _ = (absoluteVandermonde y) ^ (1 : ℝ) * (absoluteVandermonde y) ^ (2 * c - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring
  calc
    _ = (Real.Gamma c ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * c)) *
        ((absoluteVandermonde y * (absoluteVandermonde y) ^ (2 * c - 1)) * selbergEndpointProduct a b y) := by ring
    _ = _ := by rw [hp]

end CBetaE

end
