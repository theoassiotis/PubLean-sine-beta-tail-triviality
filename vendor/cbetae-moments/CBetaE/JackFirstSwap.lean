/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoVariableJackSymmetry

/-! # The first adjacent-variable swap in arbitrary rank

This is one generator only. General permutation symmetry requires the
remaining adjacent swaps, whose nontrivial kernel has a nonempty bottom row.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem firstSwap_castSucc (n : ℕ) (i : Fin (n + 2)) :
    Equiv.swap (0 : Fin (n + 3)) 1 i.castSucc = (Equiv.swap (0 : Fin (n + 2)) 1 i).castSucc := by
  by_cases h0 : i = 0
  · subst i
    simp only [Fin.castSucc_zero, Equiv.swap_apply_left, Fin.castSucc_one]
  · by_cases h1 : i = 1
    · subst i
      simp only [Fin.castSucc_one, Equiv.swap_apply_right, Fin.castSucc_zero]
    · have h0' : i.castSucc ≠ (0 : Fin (n + 3)) := by
        intro h
        apply h0
        exact Fin.castSucc_injective (n + 2) (h.trans Fin.castSucc_zero.symm)
      have h1' : i.castSucc ≠ (1 : Fin (n + 3)) := by
        intro h
        apply h1
        exact Fin.castSucc_injective (n + 2) (h.trans Fin.castSucc_one.symm)
      rw [Equiv.swap_apply_of_ne_of_ne h0' h1', Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem firstSwap_last (n : ℕ) :
    Equiv.swap (0 : Fin (n + 3)) 1 (Fin.last (n + 2)) = Fin.last (n + 2) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_one] at hv
    omega

theorem rename_firstSwap_castSucc {n : ℕ} (p : MvPolynomial (Fin (n + 2)) ℝ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin (n + 3)) 1) (MvPolynomial.rename Fin.castSucc p) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Equiv.swap (0 : Fin (n + 2)) 1) p) := by
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have he : (Equiv.swap (0 : Fin (n + 3)) 1) ∘ Fin.castSucc =
      Fin.castSucc ∘ (Equiv.swap (0 : Fin (n + 2)) 1) := by
    funext i
    exact firstSwap_castSucc n i
  rw [he]

/-- The swap x_1 <-> x_2 holds for every top signature and every positive parameter. -/
theorem jackPolynomial_firstSwap {delta : ℝ} (hd : 0 < delta) (n : ℕ) (top : Signature (n + 2)) :
    MvPolynomial.rename (Equiv.swap (0 : Fin (n + 2)) 1) (jackPolynomial delta hd top) =
      jackPolynomial delta hd top := by
  induction n with
  | zero => exact jackPolynomial_rankTwo_swap hd top
  | succ n ih =>
    rw [jackPolynomial_branching]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
      firstSwap_last, rename_firstSwap_castSucc, ih]

end CBetaE

end
