/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact scaling algebra for regularised gap powers -/

@[expose] public section

namespace CBetaE

theorem scaled_nat_gap_add_one {a b N : ℕ} (hab : b ≤ a) :
    (a : ℝ) / N - (b : ℝ) / N + 1 / N = (((a - b : ℕ) : ℝ) + 1) / N := by
  rw [Nat.cast_sub hab]
  ring

theorem four_scaled_gap_powers (p : ℝ) {x1 x2 x3 x4 t : ℝ}
    (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (ht : 0 < t) :
    (x3 / t) ^ (-p) * (x4 / t) ^ (-p) * ((x2 / t) ^ p * (x1 / t) ^ p) =
      (x1 ^ p / x4 ^ p) * (x2 ^ p / x3 ^ p) := by
  rw [Real.rpow_neg (div_pos h3 ht).le, Real.rpow_neg (div_pos h4 ht).le]
  rw [Real.div_rpow h3.le ht.le, Real.div_rpow h4.le ht.le,
    Real.div_rpow h2.le ht.le, Real.div_rpow h1.le ht.le]
  have htp := (Real.rpow_pos_of_pos ht p).ne'
  field_simp

theorem three_scaled_gap_powers (p : ℝ) {x1 x2 x3 t : ℝ}
    (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (ht : 0 < t) :
    (x3 / t) ^ (-p) * ((x2 / t) ^ p * (x1 / t) ^ p) =
      ((x1 ^ p) * (x2 ^ p) / x3 ^ p) / t ^ p := by
  rw [Real.rpow_neg (div_pos h3 ht).le, Real.div_rpow h3.le ht.le,
    Real.div_rpow h2.le ht.le, Real.div_rpow h1.le ht.le]
  have htp := (Real.rpow_pos_of_pos ht p).ne'
  field_simp

end CBetaE

end
