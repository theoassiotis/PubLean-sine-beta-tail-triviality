/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ResidueReconstruction

/-! # Every positive residue vector comes from a unique interlacing row -/

@[expose] public section

open Polynomial Finset Set

namespace CBetaE

/-- The zeros furnished by the intermediate value theorem reconstruct the
numerator polynomial, so the prescribed residues are recovered exactly. -/
theorem exists_interlacing_row_of_residues {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) :
    ∃ y : Fin n → ℝ, y ∈ interlacingBox z ∧ ∀ i, interlacingResidue z hz y i = w i := by
  classical
  choose y hy hroot using (fun i : Fin n => exists_interlacing_root_of_positive_residues hz w hw i)
  have hbox : y ∈ interlacingBox z := fun i => hy i
  have hinj : Function.Injective y := fun i j he => interlacing_index_eq_of_value_eq hz hbox hbox he
  let P := residueReconstructionPolynomial z w
  let Q : ℝ[X] := ∏ j : Fin n, (X - C (y j))
  have hPm : P.Monic := residueReconstructionPolynomial_monic z w hsum
  have hPn : P.natDegree = n := residueReconstructionPolynomial_natDegree z w hsum
  have hQm : Q.Monic := Polynomial.monic_prod_X_sub_C y Finset.univ
  have hQn : Q.natDegree = n := by simp [Q]
  have hp : P = Q := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hinj.injOn
    · rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPn]
      simp only [Finset.card_univ, Fintype.card_fin, le_refl]
    · rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPn,
        Polynomial.degree_eq_natDegree hQm.ne_zero, hQn]
    · exact hPm.trans hQm.symm
    · intro i _
      rw [hroot i]
      symm
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  refine ⟨y, hbox, ?_⟩
  intro i
  have he := congrArg (Polynomial.eval (z i)) hp
  rw [residueReconstructionPolynomial_eval] at he
  simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
  change (∏ j : Fin n, (z i - y j)) / (∏ j ∈ Finset.univ.erase i, (z i - z j)) = w i
  rw [← he, mul_div_cancel_right₀ _ (interlacingResidue_denominator_ne_zero hz i)]

theorem interlacingResidueCoordinates_surjOn {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z) :
    Set.SurjOn (interlacingResidueCoordinates z hz) (interlacingBox z) (positiveSimplex n 1) := by
  intro x hx
  let w : Fin (n + 1) → ℝ := Fin.snoc x (1 - ∑ i, x i)
  have hw : ∀ i, 0 < w i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [w, Fin.snoc_last] using sub_pos.mpr hx.2
    · simpa only [w, Fin.snoc_castSucc] using hx.1 j
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  obtain ⟨y, hy, he⟩ := exists_interlacing_row_of_residues hz w hw hsum
  refine ⟨y, hy, ?_⟩
  funext i
  simpa only [interlacingResidueCoordinates, w, Fin.snoc_castSucc] using he i.castSucc

/-- The residue-coordinate image is precisely the entire positive simplex. -/
theorem image_interlacingResidueCoordinates {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z) :
    interlacingResidueCoordinates z hz '' interlacingBox z = positiveSimplex n 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact interlacingResidueCoordinates_mem_simplex hz hy
  · exact interlacingResidueCoordinates_surjOn hz

end CBetaE

end
