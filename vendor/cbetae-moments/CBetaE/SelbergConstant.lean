/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergKernel

/-! # The explicit Gamma product for the ordered Selberg integral -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def selbergConstant (n : ℕ) (a b c : ℝ) : ℝ :=
  ((∏ i : Fin n, Real.Gamma (a + i.val * c) * Real.Gamma (b + i.val * c)) *
      (∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * c))) /
    (Real.Gamma c ^ n * ∏ i : Fin n, Real.Gamma (a + b + ((n : ℝ) + i.val - 1) * c))

theorem selbergConstant_zero (a b c : ℝ) : selbergConstant 0 a b c = 1 := by
  simp [selbergConstant]

theorem selbergConstant_succ (n : ℕ) (a b c : ℝ) :
    selbergConstant (n + 1) a b c =
      (Real.Gamma a * Real.Gamma b * Real.Gamma ((n + 1 : ℕ) * c) /
        (Real.Gamma c * Real.Gamma (a + b + (n : ℝ) * c))) *
          selbergConstant n (a + c) (b + c) c := by
  have hA : (∏ i : Fin (n + 1), Real.Gamma (a + i.val * c) * Real.Gamma (b + i.val * c)) =
      (Real.Gamma a * Real.Gamma b) *
        (∏ i : Fin n, Real.Gamma ((a + c) + i.val * c) * Real.Gamma ((b + c) + i.val * c)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show a + ((i.val : ℝ) + 1) * c = (a + c) + i.val * c by ring,
      show b + ((i.val : ℝ) + 1) * c = (b + c) + i.val * c by ring]
  have hB : (∏ i : Fin (n + 1), Real.Gamma (((i.val : ℝ) + 1) * c)) =
      (∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * c)) * Real.Gamma ((n + 1 : ℕ) * c) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  have hD : (∏ i : Fin (n + 1), Real.Gamma (a + b + ((n + 1 : ℕ) + (i.val : ℝ) - 1) * c)) =
      Real.Gamma (a + b + (n : ℝ) * c) *
        (∏ i : Fin n, Real.Gamma ((a + c) + (b + c) + ((n : ℝ) + i.val - 1) * c)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show a + b + ((n : ℝ) + 1 + 0 - 1) * c = a + b + (n : ℝ) * c by ring]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  unfold selbergConstant
  rw [hA, hB, hD, pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem selbergConstant_pos (n : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < selbergConstant n a b c := by
  apply div_pos
  · apply mul_pos
    · exact Finset.prod_pos fun i _ => mul_pos
        (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
    · exact Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (by positivity)
  · apply mul_pos (pow_pos (Real.Gamma_pos_of_pos hc) n)
    apply Finset.prod_pos
    intro i _
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hs : 0 ≤ (n : ℝ) + i.val - 1 := by linarith
    exact Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (add_pos ha hb) (mul_nonneg hs hc.le))

end CBetaE

end
