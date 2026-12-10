/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.InterlacingResidues

/-! # Injectivity of residue coordinates on strict interlacing rows -/

@[expose] public section

open Polynomial Finset Set

namespace CBetaE

/-- The Cartesian open intervals between consecutive upper coordinates. -/
def interlacingBox {n : ℕ} (z : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, z i.succ < y i ∧ y i < z i.castSucc}

theorem isOpen_interlacingBox {n : ℕ} (z : Fin (n + 1) → ℝ) : IsOpen (interlacingBox z) := by
  have he : interlacingBox z = ⋂ i : Fin n, {y | z i.succ < y i ∧ y i < z i.castSucc} := by
    ext y; simp only [interlacingBox, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem interlacingResidue_denominator_ne_zero {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, (z i - z j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_erase.mp hj).1 (hz.injective h).symm

/-- Equal residue vectors determine the monic numerator polynomial. -/
theorem rootPolynomial_eq_of_interlacingResidue_eq {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (y y' : Fin n → ℝ)
    (h : ∀ i, interlacingResidue z hz y i = interlacingResidue z hz y' i) :
    (∏ j : Fin n, (X - C (y j))) = ∏ j : Fin n, (X - C (y' j)) := by
  have hdeg (u : Fin n → ℝ) : (∏ j : Fin n, (X - C (u j))).degree <
      ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_prod_X_sub_C u Finset.univ).ne_zero]
    simp only [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hz.injective.injOn (hdeg y) (hdeg y')
  intro i _
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact (div_left_inj' (interlacingResidue_denominator_ne_zero hz i)).mp (h i)

/-- Strict interlacing places each value in a unique one of the disjoint intervals. -/
theorem interlacing_index_eq_of_value_eq {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) {y y' : Fin n → ℝ} (hy : y ∈ interlacingBox z)
    (hy' : y' ∈ interlacingBox z) {i j : Fin n} (he : y i = y' j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      have hv : i.val < j.val := hij
      omega
    have hlt := ((hy' j).2.trans_le (hz.antitone hle)).trans (hy i).1
    rw [he] at hlt
    exact lt_irrefl _ hlt
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      have hv : j.val < i.val := hji
      omega
    have hlt := ((hy i).2.trans_le (hz.antitone hle)).trans (hy' j).1
    rw [he] at hlt
    exact lt_irrefl _ hlt

/-- Dropping the last residue loses no information because their sum is one. -/
theorem all_interlacingResidue_eq_of_coordinates_eq {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) {y y' : Fin n → ℝ}
    (he : interlacingResidueCoordinates z hz y = interlacingResidueCoordinates z hz y') :
    ∀ i, interlacingResidue z hz y i = interlacingResidue z hz y' i := by
  have hhead (i : Fin n) : interlacingResidue z hz y i.castSucc = interlacingResidue z hz y' i.castSucc :=
    congrFun he i
  have hsum : (∑ i : Fin n, interlacingResidue z hz y i.castSucc) =
      ∑ i : Fin n, interlacingResidue z hz y' i.castSucc :=
    Finset.sum_congr rfl (fun i _ => hhead i)
  have hy := sum_interlacingResidue z hz y
  have hy' := sum_interlacingResidue z hz y'
  rw [Fin.sum_univ_castSucc] at hy hy'
  have hlast : interlacingResidue z hz y (Fin.last n) = interlacingResidue z hz y' (Fin.last n) := by
    linarith
  intro i
  exact Fin.lastCases hlast hhead i

theorem interlacingResidueCoordinates_injOn {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) : Set.InjOn (interlacingResidueCoordinates z hz) (interlacingBox z) := by
  intro y hy y' hy' he
  have hp := rootPolynomial_eq_of_interlacingResidue_eq hz y y'
    (all_interlacingResidue_eq_of_coordinates_eq hz he)
  funext i
  have hval := congrArg (Polynomial.eval (y i)) hp
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hval
  have hzprod : (∏ j : Fin n, (y i - y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hzprod] at hval
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hval.symm
  have hv : y i = y' j := sub_eq_zero.mp hj
  have heij := interlacing_index_eq_of_value_eq hz hy hy' hv
  simpa only [heij] using hv

end CBetaE

end
