/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SourceDensityMass

/-! # Strict positivity of the coefficient for every positive beta -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem realArrayDensity_pos {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) : 0 < realArrayDensity k q delta x := by
  apply mul_pos
  · exact Finset.prod_pos fun r _ => branchingLimitProduct_pos hd
      (leftRow_strictAnti hx r.val (by omega)) (hx.2.1 r.val r.isLt)
  · exact Finset.prod_pos fun r _ => branchingLimitProduct_pos hd
      (rightRow_strictAnti hx (r.val + 1) r.isLt)
      (rightRow_strictly_interlaces_extension hx r.val r.isLt)

theorem arrayDensity_pos {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) : 0 < arrayDensity k q delta hd x := by
  have hp : 0 < (arrayDensity k q delta hd x).toReal := by
    rw [arrayDensity_toReal_eq_realArrayDensity hd hx]
    exact realArrayDensity_pos hd hx
  by_contra hn
  have hz : arrayDensity k q delta hd x = 0 := le_antisymm (not_lt.mp hn) bot_le
  rw [hz, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

/-- The coefficient is strictly positive even when its value is infinite. -/
theorem leadingCoefficient_pos (k q : ℕ) {beta : ℝ} (hb : 0 < beta) :
    0 < leadingCoefficient k q beta hb := by
  rw [leadingCoefficient_eq_strictRegion,
    setLIntegral_pos_iff (measurable_arrayDensity k q (2 / beta) (div_pos (by norm_num) hb))]
  have he : Function.support (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb)) ∩
      strictRegion k q = strictRegion k q :=
    Set.inter_eq_right.mpr (fun _ hx => (arrayDensity_pos (div_pos (by norm_num) hb) hx).ne')
  rw [he, ← measure_congr (region_ae_eq_strictRegion k q)]
  exact volume_region_pos k q

end CBetaE.Continuous

end
