/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DixonEndpointProducts

/-! # The endpoint-parameter integration order in Selberg's recursion -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

theorem lintegral_selbergDoubleKernel_upper {n : ℕ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {z : Fin n → ℝ}
    (hz : z ∈ orderedUnitRegion n) :
    (∫⁻ y in interlacingBox (Continuous.edgeExtension z), selbergDoubleKernel a b c z y) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b * Real.Gamma c ^ n /
        Real.Gamma (a + b + (n : ℝ) * c)) * selbergKernel (a + c) (b + c) c z := by
  have hZ := absoluteVandermonde_pos hz.1.injective
  have hG : 0 < Real.Gamma a * Real.Gamma b * Real.Gamma c ^ n /
      Real.Gamma (a + b + (n : ℝ) * c) :=
    div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (pow_pos (Real.Gamma_pos_of_pos hc) _)) (Real.Gamma_pos_of_pos (by positivity))
  have he : (∫⁻ y in interlacingBox (Continuous.edgeExtension z), selbergDoubleKernel a b c z y) =
      ENNReal.ofReal (absoluteVandermonde z) *
        ∫⁻ y in interlacingBox (Continuous.edgeExtension z),
          ENNReal.ofReal (absoluteVandermonde y *
            dixonCrossProduct (Continuous.edgeExtension z) (selbergEndpointParameters n a b c) y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun (isOpen_interlacingBox (Continuous.edgeExtension z)).measurableSet
    intro y hy
    have hyR := ((interlacing_endpoint_iff z y).mp hy).1
    change ENNReal.ofReal (absoluteVandermonde z * absoluteVandermonde y *
        selbergEndpointProduct a b y * dixonCrossProduct y (fun _ => c) z) =
      ENNReal.ofReal (absoluteVandermonde z) * ENNReal.ofReal (absoluteVandermonde y *
        dixonCrossProduct (Continuous.edgeExtension z) (selbergEndpointParameters n a b c) y)
    rw [← ENNReal.ofReal_mul hZ.le, dixonCrossProduct_endpoints a b c z hyR]
    congr 1
    ring
  rw [he, lintegral_dixon_anderson (edgeExtension_strictAnti_of_orderedUnitRegion hz)
      (selbergEndpointParameters n a b c) (selbergEndpointParameters_pos n ha hb hc),
    dixonUpperProduct_endpoints a b c hz, prod_Gamma_selbergEndpointParameters,
    sum_selbergEndpointParameters, ← ENNReal.ofReal_mul hZ.le,
    selbergKernel, ← ENNReal.ofReal_mul hG.le]
  apply congrArg ENNReal.ofReal
  have hp : absoluteVandermonde z * (absoluteVandermonde z) ^ (2 * c - 1) =
      (absoluteVandermonde z) ^ (2 * c) := by
    calc
      _ = (absoluteVandermonde z) ^ (1 : ℝ) * (absoluteVandermonde z) ^ (2 * c - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hZ]; congr 1; ring
  calc
    _ = (Real.Gamma a * Real.Gamma b * Real.Gamma c ^ n / Real.Gamma (a + b + (n : ℝ) * c)) *
        ((absoluteVandermonde z * (absoluteVandermonde z) ^ (2 * c - 1)) *
          selbergEndpointProduct (a + c) (b + c) z) := by ring
    _ = _ := by rw [hp]

end CBetaE

end
