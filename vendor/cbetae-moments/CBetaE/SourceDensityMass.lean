/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SourceAtomProducts
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

                                                                                 

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem arrayDensity_ne_top {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) : arrayDensity k q delta hd x ≠ ⊤ := by
  unfold arrayDensity
  apply ENNReal.mul_ne_top
  · apply ENNReal.prod_ne_top
    intro r _
    rw [branchingDensity_eq_ofReal_limit hd (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)]
    exact ENNReal.ofReal_ne_top
  · apply ENNReal.prod_ne_top
    intro r _
    rw [branchingDensity_eq_ofReal_limit hd (rightRow_strictAnti hx _ _)
      (rightRow_strictly_interlaces_extension hx r.val r.isLt)]
    exact ENNReal.ofReal_ne_top

theorem ofReal_sourceAtom_product {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    ENNReal.ofReal (affinePowerProduct (sourceGap k q) (sourcePower k q delta) x) =
      ENNReal.ofReal (Real.Gamma delta ^ ((k * q) ^ 2)) * arrayDensity k q delta hd x := by
  rw [sourceAtom_product_eq_density hd hx,
    ENNReal.ofReal_mul (pow_pos (Real.Gamma_pos_of_pos hd) _).le,
    ENNReal.ofReal_toReal (arrayDensity_ne_top hd hx)]

theorem sourceAtom_integral_eq_density {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {s : Set (FreeIndex k q → ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ strictRegion k q) :
    (∫⁻ x in s, ENNReal.ofReal (affinePowerProduct (sourceGap k q) (sourcePower k q delta) x)) =
      ENNReal.ofReal (Real.Gamma delta ^ ((k * q) ^ 2)) * ∫⁻ x in s, arrayDensity k q delta hd x := by
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal (Real.Gamma delta ^ ((k * q) ^ 2)) *
        arrayDensity k q delta hd x :=
      setLIntegral_congr_fun hs (fun _ hx => ofReal_sourceAtom_product hd (hsub hx))
    _ = _ := lintegral_const_mul _ (measurable_arrayDensity k q delta hd)

end CBetaE.Continuous

end
