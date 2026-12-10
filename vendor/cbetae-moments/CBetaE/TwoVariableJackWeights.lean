/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackBranchingRecursion
public import CBetaE.GammaRatios

/-! # Reflection of the actual two-variable Jack branching coefficient -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The one intermediate entry in a two-variable branching edge. -/
theorem branchingProduct_two {delta : ℝ} (mu : Fin 1 → ℕ) (top : Fin 2 → ℕ) :
    branchingProduct delta mu top = branchFactor delta (top 0) (mu 0) (mu 0) (top 1) 0 := by
  simp only [branchingProduct, Fin.prod_univ_one, le_refl, ite_true, Fin.val_zero, Nat.sub_self]
  rfl

/-- A symmetric Gamma expression for a single two-variable branching coefficient. -/
theorem branchFactor_two_gamma {delta : ℝ} (hd : 0 < delta) {a b t : ℕ}
    (hbt : b ≤ t) (hta : t ≤ a) :
    branchFactor delta a t t b 0 =
      Real.Gamma (delta + (t : ℝ) - b) * Real.Gamma (delta + (a : ℝ) - t) *
        Real.Gamma ((a : ℝ) - b + 1) /
      (Real.Gamma delta * Real.Gamma ((t : ℝ) - b + 1) *
        Real.Gamma ((a : ℝ) - t + 1) * Real.Gamma (delta + (a : ℝ) - b)) := by
  have hbtR : (b : ℝ) ≤ t := by exact_mod_cast hbt
  have htaR : (t : ℝ) ≤ a := by exact_mod_cast hta
  have hbaR : (b : ℝ) ≤ a := hbtR.trans htaR
  unfold branchFactor
  simp only [Nat.cast_zero, mul_zero, sub_self, zero_add, add_zero]
  rw [rising_eq_gamma_ratio hd, rising_eq_gamma_ratio (by linarith : 0 < (a : ℝ) - t + 1),
    rising_eq_gamma_ratio (by norm_num : (0 : ℝ) < 1),
    rising_eq_gamma_ratio (by linarith : 0 < (a : ℝ) - t + delta)]
  rw [Nat.cast_sub hbt, Real.Gamma_one]
  have h₁ : delta + ((t : ℝ) - b) = delta + (t : ℝ) - b := by ring
  have h₂ : (a : ℝ) - t + 1 + ((t : ℝ) - b) = (a : ℝ) - b + 1 := by ring
  have h₃ : 1 + ((t : ℝ) - b) = (t : ℝ) - b + 1 := by ring
  have h₄ : (a : ℝ) - t + delta + ((t : ℝ) - b) = delta + (a : ℝ) - b := by ring
  have h₅ : (a : ℝ) - t + delta = delta + (a : ℝ) - t := by ring
  rw [h₁, h₂, h₃, h₄, h₅]
  have hgδ := (Real.Gamma_pos_of_pos hd).ne'
  have hgt := (Real.Gamma_pos_of_pos (by linarith : 0 < (t : ℝ) - b + 1)).ne'
  have hga := (Real.Gamma_pos_of_pos (by linarith : 0 < (a : ℝ) - t + 1)).ne'
  have hgd := (Real.Gamma_pos_of_pos (by linarith : 0 < delta + (a : ℝ) - b)).ne'
  have hgat := (Real.Gamma_pos_of_pos (by linarith : 0 < delta + (a : ℝ) - t)).ne'
  field_simp

/-- Reflection t -> a+b-t swaps the two monomial exponents and preserves the weight. -/
theorem branchFactor_two_reflection {delta : ℝ} (hd : 0 < delta) {a b t : ℕ}
    (hbt : b ≤ t) (hta : t ≤ a) :
    branchFactor delta a (a + b - t) (a + b - t) b 0 = branchFactor delta a t t b 0 := by
  have hl : b ≤ a + b - t := by omega
  have hu : a + b - t ≤ a := by omega
  rw [branchFactor_two_gamma hd hl hu, branchFactor_two_gamma hd hbt hta]
  have he : ((a + b - t : ℕ) : ℝ) = (a : ℝ) + b - t := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  rw [he]
  have h₁ : delta + ((a : ℝ) + b - t) - b = delta + (a : ℝ) - t := by ring
  have h₂ : delta + (a : ℝ) - ((a : ℝ) + b - t) = delta + (t : ℝ) - b := by ring
  have h₃ : (a : ℝ) + b - t - b + 1 = (a : ℝ) - t + 1 := by ring
  have h₄ : (a : ℝ) - ((a : ℝ) + b - t) + 1 = (t : ℝ) - b + 1 := by ring
  rw [h₁, h₂, h₃, h₄]
  congr 1 <;> ring

end CBetaE

end
