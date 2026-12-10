/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergUpperIntegral

/-! # Anderson's recursion for the ordered Selberg integral -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

/-- The recursion follows by evaluating a single nonnegative double integral
in its two Tonelli orders. Finiteness is a consequence, not a premise. -/
theorem orderedSelbergIntegral_succ (n : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    orderedSelbergIntegral (n + 1) a b c =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b * Real.Gamma ((n + 1 : ℕ) * c) /
        (Real.Gamma c * Real.Gamma (a + b + (n : ℝ) * c))) *
          orderedSelbergIntegral n (a + c) (b + c) c := by
  let Ky : ℝ := Real.Gamma c ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * c)
  let Kz : ℝ := Real.Gamma a * Real.Gamma b * Real.Gamma c ^ n /
    Real.Gamma (a + b + (n : ℝ) * c)
  have hgc := Real.Gamma_pos_of_pos hc
  have hgm := Real.Gamma_pos_of_pos (mul_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hc)
  have hgs := Real.Gamma_pos_of_pos (show 0 < a + b + (n : ℝ) * c by positivity)
  have hKy : 0 < Ky := div_pos (pow_pos hgc _) hgm
  have hswap := selberg_lintegral_swap (n := n) (selbergDoubleKernel a b c)
    (measurable_selbergDoubleKernel a b c)
  have hleft :
      (∫⁻ z in orderedUnitRegion n, ∫⁻ y in interlacingBox (Continuous.edgeExtension z), selbergDoubleKernel a b c z y) =
        ENNReal.ofReal Kz * orderedSelbergIntegral n (a + c) (b + c) c := by
    calc
      _ = ∫⁻ z in orderedUnitRegion n, ENNReal.ofReal Kz * selbergKernel (a + c) (b + c) c z :=
        setLIntegral_congr_fun (isOpen_orderedUnitRegion n).measurableSet
          (fun _ hz => lintegral_selbergDoubleKernel_upper ha hb hc hz)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hright :
      (∫⁻ y in orderedUnitRegion (n + 1), ∫⁻ z in interlacingBox y, selbergDoubleKernel a b c z y) =
        ENNReal.ofReal Ky * orderedSelbergIntegral (n + 1) a b c := by
    calc
      _ = ∫⁻ y in orderedUnitRegion (n + 1), ENNReal.ofReal Ky * selbergKernel a b c y :=
        setLIntegral_congr_fun (isOpen_orderedUnitRegion (n + 1)).measurableSet
          (fun _ hy => lintegral_selbergDoubleKernel_lower a b hc hy)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have heq : ENNReal.ofReal Ky * orderedSelbergIntegral (n + 1) a b c =
      ENNReal.ofReal Kz * orderedSelbergIntegral n (a + c) (b + c) c := by
    rw [← hright, ← hleft]
    exact hswap.symm
  calc
    _ = ENNReal.ofReal Ky⁻¹ * (ENNReal.ofReal Ky * orderedSelbergIntegral (n + 1) a b c) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hKy).le, inv_mul_cancel₀ hKy.ne',
        ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal Ky⁻¹ * (ENNReal.ofReal Kz * orderedSelbergIntegral n (a + c) (b + c) c) := by rw [heq]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hKy).le]
      apply congrArg (fun r : ℝ≥0∞ => r * orderedSelbergIntegral n (a + c) (b + c) c)
      apply congrArg ENNReal.ofReal
      dsimp [Ky, Kz]
      rw [pow_succ]
      field_simp [hgc.ne', hgm.ne', hgs.ne', (pow_pos hgc n).ne']

end CBetaE

end
