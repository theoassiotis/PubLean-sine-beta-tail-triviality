/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GammaArithmeticProducts

/-! # Gauss multiplication in a normalized ratio form, proved by Bohr--Mollerup -/

@[expose] public section

open Finset Set
open scoped Classical

namespace CBetaE

noncomputable def normalizedGammaArithmeticProduct (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) ^ (x - 1) * gammaArithmeticProduct n x / gammaArithmeticProduct n 1

theorem normalizedGammaArithmeticProduct_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 < normalizedGammaArithmeticProduct n x := by
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (gammaArithmeticProduct_pos hn hx))
    (gammaArithmeticProduct_pos hn (by norm_num))

theorem normalizedGammaArithmeticProduct_one {n : ℕ} (hn : 0 < n) :
    normalizedGammaArithmeticProduct n 1 = 1 := by
  unfold normalizedGammaArithmeticProduct
  rw [sub_self, Real.rpow_zero, one_mul, div_self (gammaArithmeticProduct_pos hn (by norm_num)).ne']

theorem normalizedGammaArithmeticProduct_add_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    normalizedGammaArithmeticProduct n (x + 1) = x * normalizedGammaArithmeticProduct n x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
    calc
      _ = (n : ℝ) ^ (x - 1 + 1) := by congr 1; ring
      _ = (n : ℝ) ^ (x - 1) * (n : ℝ) ^ (1 : ℝ) := Real.rpow_add (Nat.cast_pos.mpr hn) _ _
      _ = _ := by rw [Real.rpow_one]
  unfold normalizedGammaArithmeticProduct
  rw [add_sub_cancel_right, gammaArithmeticProduct_add_one hn hx, hp]
  field_simp

theorem log_normalizedGammaArithmeticProduct {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    Real.log (normalizedGammaArithmeticProduct n x) = (x - 1) * Real.log n +
      (∑ j : Fin n, Real.log (Real.Gamma ((x + j.val) / n))) - Real.log (gammaArithmeticProduct n 1) := by
  unfold normalizedGammaArithmeticProduct
  rw [Real.log_div (mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
      (gammaArithmeticProduct_pos hn hx).ne') (gammaArithmeticProduct_pos hn (by norm_num)).ne',
    Real.log_mul (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
      (gammaArithmeticProduct_pos hn hx).ne', Real.log_rpow (Nat.cast_pos.mpr hn)]
  congr 1
  congr 1
  exact Real.log_prod (fun j _ => (Real.Gamma_pos_of_pos
    (div_pos (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hn))).ne')

theorem convexOn_log_normalizedGammaArithmeticProduct {n : ℕ} (hn : 0 < n) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ normalizedGammaArithmeticProduct n) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 < a * x + b * y := by
    exact (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  change Real.log (normalizedGammaArithmeticProduct n (a * x + b * y)) ≤
    a * Real.log (normalizedGammaArithmeticProduct n x) + b * Real.log (normalizedGammaArithmeticProduct n y)
  rw [log_normalizedGammaArithmeticProduct hn hxy, log_normalizedGammaArithmeticProduct hn hx,
    log_normalizedGammaArithmeticProduct hn hy]
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ =>
    (convexOn_log_gammaArithmeticFactor hn j).2 hx hy ha hb hab)
  simp only [smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  linear_combination hs + (Real.log (n : ℝ) + Real.log (gammaArithmeticProduct n 1)) * hab

theorem normalizedGammaArithmeticProduct_eq_Gamma {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    normalizedGammaArithmeticProduct n x = Real.Gamma x :=
  Real.eq_Gamma_of_log_convex (convexOn_log_normalizedGammaArithmeticProduct hn)
    (fun {_} hy => normalizedGammaArithmeticProduct_add_one hn hy)
    (fun {_} hy => normalizedGammaArithmeticProduct_pos hn hy)
    (normalizedGammaArithmeticProduct_one hn) hx

theorem Gamma_multiplication_ratio {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    (n : ℝ) ^ ((n : ℝ) * r) *
      (∏ j : Fin n, Real.Gamma (r + ((j.val + 1 : ℝ) / n)) /
        Real.Gamma ((j.val + 1 : ℝ) / n)) = Real.Gamma ((n : ℝ) * r + 1) := by
  have h := normalizedGammaArithmeticProduct_eq_Gamma hn
    (show 0 < (n : ℝ) * r + 1 by positivity)
  unfold normalizedGammaArithmeticProduct gammaArithmeticProduct at h
  rw [add_sub_cancel_right, mul_div_assoc, ← prod_div_distrib] at h
  convert h using 1
  congr 1
  apply prod_congr rfl
  intro j hj
  congr 2
  · field_simp
    ring
  · ring

end CBetaE

end
