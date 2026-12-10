/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonBetaProduct

/-! # Evaluation of every nonnegative real moment of the beta product -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem integral_dysonBetaProduct_rpow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, dysonBetaProduct n x ^ r ∂dysonBetaProductMeasure n) =
      Real.Gamma ((n + 1 : ℝ) * r + 1) / Real.Gamma (r + 1) ^ (n + 1) := by
  rw [integral_dysonBetaProduct_rpow_product n hr]
  have hm := Gamma_multiplication_ratio (Nat.succ_pos n) hr
  rw [Fin.prod_univ_castSucc] at hm
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ] at hm
  rw [div_self (by positivity : (n + 1 : ℝ) ≠ 0), Real.Gamma_one, div_one] at hm
  have hc : ((n + 1 : ℝ) ^ (n + 1)) ^ r = (n + 1 : ℝ) ^ ((n + 1 : ℝ) * r) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Real.rpow_natCast_mul (x := (n + 1 : ℝ)) (by positivity) (n + 1) r).symm
  have hg : Real.Gamma (r + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity : 0 < r + 1)).ne'
  have hprod : (∏ j : Fin n, Real.Gamma (dysonBetaShape n j + r) /
      (Real.Gamma (dysonBetaShape n j) * Real.Gamma (1 + r))) =
      (∏ j : Fin n, Real.Gamma (r + (j.val + 1 : ℝ) / (n + 1 : ℝ)) /
        Real.Gamma ((j.val + 1 : ℝ) / (n + 1 : ℝ))) / Real.Gamma (r + 1) ^ n := by
    rw [show (1 : ℝ) + r = r + 1 by ring]
    simp only [div_mul_eq_div_div, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 2
    apply prod_congr rfl
    intro j hj
    change Real.Gamma (dysonBetaShape n j + r) = Real.Gamma (r + dysonBetaShape n j)
    rw [add_comm]
  rw [hprod, hc]
  rw [← hm]
  rw [pow_succ]
  field_simp

theorem integral_dysonBetaProduct_pow (n m : ℕ) :
    (∫ x, dysonBetaProduct n x ^ m ∂dysonBetaProductMeasure n) =
      (((n + 1) * m).factorial : ℝ) / ((m.factorial : ℝ) ^ (n + 1)) := by
  have h := integral_dysonBetaProduct_rpow n (Nat.cast_nonneg m)
  simp only [Real.rpow_natCast] at h
  rw [show (n + 1 : ℝ) * (m : ℝ) + 1 = (((n + 1) * m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h
  exact h

end CBetaE

end
