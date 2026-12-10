/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Arithmetic Gamma products for the real Dyson parameter -/

@[expose] public section

open Finset Set
open scoped Classical

namespace CBetaE

noncomputable def gammaArithmeticProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j : Fin n, Real.Gamma ((x + j.val) / n)

theorem gammaArithmeticProduct_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 < gammaArithmeticProduct n x := by
  apply prod_pos
  intro j hj
  apply Real.Gamma_pos_of_pos
  exact div_pos (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hn)

theorem gammaArithmeticProduct_add_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    gammaArithmeticProduct n (x + 1) = (x / n) * gammaArithmeticProduct n x := by
  let f : Fin (n + 1) → ℝ := fun j => Real.Gamma ((x + j.val) / n)
  have h := (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
  have hshift : (∏ j : Fin n, f j.succ) = gammaArithmeticProduct n (x + 1) := by
    apply prod_congr rfl
    intro j hj
    simp only [f, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  have hlast : f (Fin.last n) = (x / n) * Real.Gamma (x / n) := by
    dsimp only [f, Fin.val_last]
    rw [show (x + (n : ℝ)) / n = x / n + 1 by field_simp,
      Real.Gamma_add_one (ne_of_gt (div_pos hx (Nat.cast_pos.mpr hn)))]
  have h0 : f 0 = Real.Gamma (x / n) := by simp only [f, Fin.val_zero, Nat.cast_zero, add_zero]
  have hc : (∏ j : Fin n, f j.castSucc) = gammaArithmeticProduct n x := rfl
  rw [h0, hshift, hc, hlast] at h
  apply mul_left_cancel₀ (Real.Gamma_pos_of_pos (div_pos hx (Nat.cast_pos.mpr hn))).ne'
  linear_combination h

theorem convexOn_log_gammaArithmeticFactor {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => Real.log (Real.Gamma ((x + j.val) / n))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < (x + j.val) / n := div_pos
    (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hn)
  have hy' : 0 < (y + j.val) / n := div_pos
    (add_pos_of_pos_of_nonneg hy (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hn)
  have h := Real.convexOn_log_Gamma.2 hx' hy' ha hb hab
  change Real.log (Real.Gamma ((a * x + b * y + j.val) / n)) ≤
    a * Real.log (Real.Gamma ((x + j.val) / n)) + b * Real.log (Real.Gamma ((y + j.val) / n))
  have he : (a * x + b * y + j.val) / n =
      a * ((x + j.val) / n) + b * ((y + j.val) / n) := by
    field_simp
    nlinarith
  rw [he]
  exact h

end CBetaE

end
