/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoVariableJackWeights
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FinCases

/-! # Symmetry in rank two, proved from the literal branching coefficients -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Reflect the intermediate entry inside its interlacing interval. -/
def reflectLowerTwo {top : Signature 2} (mu : LowerSignature top) : LowerSignature top :=
  ⟨constantSignature 1 (top.val 0 + top.val 1 - mu.val.val 0), by
    intro i
    have hb := (mu.property 0).1
    have ht := (mu.property 0).2
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hb ht
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change top.val 1 ≤ top.val 0 + top.val 1 - mu.val.val 0 ∧
      top.val 0 + top.val 1 - mu.val.val 0 ≤ top.val 0
    constructor <;> omega⟩

theorem reflectLowerTwo_involutive (top : Signature 2) :
    Function.Involutive (reflectLowerTwo (top := top)) := by
  intro mu
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have hb := (mu.property 0).1
  have ht := (mu.property 0).2
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hb ht
  change top.val 0 + top.val 1 - (top.val 0 + top.val 1 - mu.val.val 0) = mu.val.val 0
  omega

def reflectLowerTwoEquiv (top : Signature 2) : LowerSignature top ≃ LowerSignature top :=
  ⟨reflectLowerTwo, reflectLowerTwo, reflectLowerTwo_involutive top, reflectLowerTwo_involutive top⟩

theorem branchingProduct_reflectLowerTwo {delta : ℝ} (hd : 0 < delta)
    (top : Signature 2) (mu : LowerSignature top) :
    branchingProduct delta (reflectLowerTwo mu).val.val top.val =
      branchingProduct delta mu.val.val top.val := by
  rw [branchingProduct_two, branchingProduct_two]
  exact branchFactor_two_reflection hd (mu.property 0).1 (mu.property 0).2

/-- A one-variable source polynomial has its prescribed single monomial. -/
theorem jackPolynomial_rankOne {delta : ℝ} (hd : 0 < delta) (top : Signature 1) :
    jackPolynomial delta hd top = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ top.val 0 := by
  have he : top = constantSignature 1 (top.val 0) := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    rfl
  rw [he, jackPolynomial_constantSignature]
  simp only [Fin.prod_univ_one]
  rfl

/-- The full two-variable polynomial, with no unidentified Jack input. -/
theorem jackPolynomial_rankTwo_expansion {delta : ℝ} (hd : 0 < delta) (top : Signature 2) :
    jackPolynomial delta hd top = ∑ mu : LowerSignature top,
      MvPolynomial.C (branchingProduct delta mu.val.val top.val) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ mu.val.val 0 *
          MvPolynomial.X 1 ^ (top.val 0 + top.val 1 - mu.val.val 0) := by
  rw [jackPolynomial_branching]
  apply Finset.sum_congr rfl
  intro mu _
  rw [jackPolynomial_rankOne hd]
  simp only [map_pow, MvPolynomial.rename_X, rowSum, Fin.sum_univ_one]
  rfl

/-- The adjacent-variable swap in rank two, for every nonnegative top and delta>0. -/
theorem jackPolynomial_rankTwo_swap {delta : ℝ} (hd : 0 < delta) (top : Signature 2) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (jackPolynomial delta hd top) =
      jackPolynomial delta hd top := by
  rw [jackPolynomial_rankTwo_expansion hd]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  apply Fintype.sum_equiv (reflectLowerTwoEquiv top)
  intro mu
  have ht := (mu.property 0).2
  have hb := (mu.property 0).1
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hb ht
  have hweight := branchingProduct_reflectLowerTwo hd top mu
  change _ = MvPolynomial.C (branchingProduct delta (reflectLowerTwo mu).val.val top.val) *
    MvPolynomial.X 0 ^ (top.val 0 + top.val 1 - mu.val.val 0) *
      MvPolynomial.X 1 ^ (top.val 0 + top.val 1 - (top.val 0 + top.val 1 - mu.val.val 0))
  have he : top.val 0 + top.val 1 - (top.val 0 + top.val 1 - mu.val.val 0) = mu.val.val 0 := by omega
  rw [he, hweight]
  ring

/-- Full permutation symmetry in rank two, proved rather than assumed. -/
theorem isSymmetric_jackPolynomial_rankTwo {delta : ℝ} (hd : 0 < delta) (top : Signature 2) :
    (jackPolynomial delta hd top).IsSymmetric := by
  intro e
  have hc (i : Fin 2) : i = 0 ∨ i = 1 := by
    fin_cases i <;> simp
  by_cases he : e 0 = 0
  · have he1 : e 1 = 1 := by
      have hn : e 1 ≠ 0 := fun h => by
        have hi := e.injective (h.trans he.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) hi
      exact (hc (e 1)).resolve_left hn
    have heq : e = Equiv.refl (Fin 2) := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact he
      · exact he1
    rw [heq]
    exact MvPolynomial.rename_id_apply _
  · have he0 : e 0 = 1 := (hc (e 0)).resolve_left he
    have he1 : e 1 = 0 := by
      have hn : e 1 ≠ 1 := fun h => by
        have hi := e.injective (h.trans he0.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) hi
      exact (hc (e 1)).resolve_right hn
    have heq : e = Equiv.swap (0 : Fin 2) 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · change e 0 = Equiv.swap (0 : Fin 2) 1 0
        rw [Equiv.swap_apply_left]
        exact he0
      · change e 1 = Equiv.swap (0 : Fin 2) 1 1
        rw [Equiv.swap_apply_right]
        exact he1
    rw [heq]
    exact jackPolynomial_rankTwo_swap hd top

end CBetaE

end
