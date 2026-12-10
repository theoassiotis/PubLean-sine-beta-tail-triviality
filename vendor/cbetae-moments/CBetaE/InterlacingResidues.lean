/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DirichletSimplex
public import Mathlib.LinearAlgebra.Lagrange
public import CBetaE.BranchingContinuousIdentity

/-! # Residue coordinates for the interlacing-to-simplex transformation -/

@[expose] public section

open Polynomial Finset

namespace CBetaE

/-- Residues of prod(X-y_j)/prod(X-z_i) at a strictly ordered upper row. -/
noncomputable def interlacingResidue {n : ℕ} (z : Fin (n + 1) → ℝ) (_hz : StrictAnti z)
    (y : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  (∏ j, (z i - y j)) / ∏ j ∈ Finset.univ.erase i, (z i - z j)

theorem prod_erase_eq_prod_succAbove {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, f (i.succAbove j) := by
  classical
  symm
  apply Finset.prod_bij (fun j _ => i.succAbove j)
  · intro j _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩
  · intro j _ k _ hjk
    exact Fin.succAbove_right_injective hjk
  · intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intro _ _; rfl

theorem interlacingResidue_eq_prod_ratios {n : ℕ} (z : Fin (n + 1) → ℝ) (hz : StrictAnti z)
    (y : Fin n → ℝ) (i : Fin (n + 1)) :
    interlacingResidue z hz y i = ∏ j : Fin n, (z i - y j) / (z i - z (i.succAbove j)) := by
  rw [interlacingResidue, prod_erase_eq_prod_succAbove, Finset.prod_div_distrib]

/-- Lagrange interpolation gives total residue one without any hypothesis on
lower-row ordering. The upper-row strictness certifies distinct interpolation nodes. -/
theorem sum_interlacingResidue {n : ℕ} (z : Fin (n + 1) → ℝ) (hz : StrictAnti z)
    (y : Fin n → ℝ) : ∑ i, interlacingResidue z hz y i = 1 := by
  let P : ℝ[X] := ∏ j : Fin n, (X - C (y j))
  have hmonic : P.Monic := Polynomial.monic_prod_X_sub_C y Finset.univ
  have hnat : P.natDegree = n := by simp [P]
  have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hnat, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have hcoeff : P.coeff n = 1 := by simpa only [hnat] using hmonic.coeff_natDegree
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := z) hz.injective.injOn hdeg
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hcoeff] at h
  simpa only [interlacingResidue, P, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] using h.symm

/-- Every residue is positive for a strictly interlacing pair. -/
theorem interlacingResidue_pos {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    {y : Fin n → ℝ} (hi : ∀ j, z j.succ < y j ∧ y j < z j.castSucc) (i : Fin (n + 1)) :
    0 < interlacingResidue z hz y i := by
  rw [interlacingResidue_eq_prod_ratios]
  apply Finset.prod_pos
  intro j _
  by_cases hj : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i j hj]
    have hji : j.succ ≤ i := by
      change j.val + 1 ≤ i.val
      have hj' : j.val < i.val := hj
      omega
    exact div_pos_of_neg_of_neg (sub_neg.mpr ((hz.antitone hji).trans_lt (hi j).1))
      (sub_neg.mpr (hz hj))
  · have hij : i ≤ j.castSucc := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc i j hij]
    have hij' : i < j.succ := by
      change i.val < j.val + 1
      have hij'' : i.val ≤ j.val := hij
      omega
    exact div_pos (sub_pos.mpr ((hi j).2.trans_le (hz.antitone hij)))
      (sub_pos.mpr (hz hij'))

/-- Free simplex coordinates, with the last residue eliminated by sum=1. -/
noncomputable def interlacingResidueCoordinates {n : ℕ} (z : Fin (n + 1) → ℝ)
    (hz : StrictAnti z) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => interlacingResidue z hz y i.castSucc

theorem interlacingResidueCoordinates_mem_simplex {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) {y : Fin n → ℝ}
    (hi : ∀ j, z j.succ < y j ∧ y j < z j.castSucc) :
    interlacingResidueCoordinates z hz y ∈ positiveSimplex n 1 := by
  refine ⟨fun i => interlacingResidue_pos hz hi i.castSucc, ?_⟩
  have h := sum_interlacingResidue z hz y
  rw [Fin.sum_univ_castSucc] at h
  have hp := interlacingResidue_pos hz hi (Fin.last n)
  change ∑ i : Fin n, interlacingResidue z hz y i.castSucc < 1
  linarith

end CBetaE

end
