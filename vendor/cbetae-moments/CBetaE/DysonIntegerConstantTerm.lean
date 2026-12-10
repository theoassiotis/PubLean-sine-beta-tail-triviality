/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonFourierBoundary
public import CBetaE.DysonFactorialRecursion

/-! # Dyson's constant-term theorem for arbitrary nonnegative integer exponents -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

/-- Good's recursion and its Fourier boundary values determine the exact
factorial quotient. The integral is the literal torus integral. -/
theorem dysonConstantTerm_eq_factorialRatio (n : ℕ) :
    ∀ a : Fin n → ℕ, dysonConstantTerm a = dysonFactorialRatio a := by
  induction n with
  | zero =>
    intro a
    simp only [dysonConstantTerm, dysonAngularIntegrand, dysonFactorialRatio,
      univ_eq_empty, prod_empty, sum_empty, Nat.factorial_zero, Nat.cast_one, div_one,
      integral_const, probReal_univ, one_smul]
  | succ n ih =>
    intro a
    generalize hS : (∑ i, a i) = S
    induction S using Nat.strong_induction_on generalizing a with
    | h S hrec =>
      by_cases hz : ∃ i, a i = 0
      · obtain ⟨i, hi⟩ := hz
        rw [dysonConstantTerm_zero_coordinate i a hi, ih,
          dysonFactorialRatio_zero_coordinate i a hi]
      · have ha : ∀ i, 0 < a i := by
          intro i
          exact Nat.pos_of_ne_zero (fun he => hz ⟨i, he⟩)
        rw [dysonConstantTerm_good_recursion (by omega) a ha,
          dysonFactorialRatio_good_recursion (by omega) a ha]
        apply sum_congr rfl
        intro k hk
        apply hrec (∑ i, dysonLowerExponent a k i)
        · rw [sum_dysonLowerExponent a k (ha k), hS]
          have hpos : 0 < S := by
            rw [← hS]
            exact sum_pos' (fun i _ => (ha i).le) ⟨k, mem_univ _, ha k⟩
          omega
        · rfl

end CBetaE

end
