/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.InterlacingDenominatorSigns
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! # Reconstructing interlacing roots from positive residues -/

@[expose] public section

open Polynomial Finset Set

namespace CBetaE

/-- The numerator reconstructed from residues at the upper-row poles. -/
noncomputable def residueReconstructionPolynomial {n : ℕ} (z w : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))

theorem residueReconstructionPolynomial_eval {n : ℕ} (z w : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (residueReconstructionPolynomial z w).eval (z i) =
      w i * ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  classical
  rw [residueReconstructionPolynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have he : (∏ k ∈ Finset.univ.erase j, (z i - z k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (sub_self _)
    rw [he, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem residueReconstructionPolynomial_natDegree_le {n : ℕ} (z w : Fin (n + 1) → ℝ) :
    (residueReconstructionPolynomial z w).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  simp

theorem residueReconstructionPolynomial_coeff_top {n : ℕ} (z w : Fin (n + 1) → ℝ) :
    (residueReconstructionPolynomial z w).coeff n = ∑ i, w i := by
  rw [residueReconstructionPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_C_mul]
  have hm := Polynomial.monic_prod_X_sub_C z (Finset.univ.erase i)
  have hn : (∏ j ∈ Finset.univ.erase i, (X - C (z j))).natDegree = n := by simp
  have hc : (∏ j ∈ Finset.univ.erase i, (X - C (z j))).coeff n = 1 := by
    simpa only [hn] using hm.coeff_natDegree
  rw [hc, mul_one]

theorem residueReconstructionPolynomial_monic {n : ℕ} (z w : Fin (n + 1) → ℝ)
    (hw : ∑ i, w i = 1) : (residueReconstructionPolynomial z w).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
    (residueReconstructionPolynomial_natDegree_le z w)
  rw [residueReconstructionPolynomial_coeff_top, hw]

theorem residueReconstructionPolynomial_natDegree {n : ℕ} (z w : Fin (n + 1) → ℝ)
    (hw : ∑ i, w i = 1) : (residueReconstructionPolynomial z w).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (residueReconstructionPolynomial_natDegree_le z w)
  rw [residueReconstructionPolynomial_coeff_top, hw]
  exact one_ne_zero

/-- Positive residues force a real zero in every open interval between poles. -/
theorem exists_interlacing_root_of_positive_residues {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    ∃ t : ℝ, t ∈ Ioo (z i.succ) (z i.castSucc) ∧
      (residueReconstructionPolynomial z w).eval t = 0 := by
  let P := residueReconstructionPolynomial z w
  have hlt : z i.succ < z i.castSucc := hz (by change i.val < i.val + 1; omega)
  have hmul : P.eval (z i.castSucc) * P.eval (z i.succ) < 0 := by
    rw [residueReconstructionPolynomial_eval, residueReconstructionPolynomial_eval]
    calc
      _ = (w i.castSucc * w i.succ) *
          ((∏ j ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z j)) *
            (∏ j ∈ Finset.univ.erase i.succ, (z i.succ - z j))) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos (hw i.castSucc) (hw i.succ))
        (interlacing_adjacent_denominators_mul_neg hz i)
  rcases mul_neg_iff.mp hmul with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
  · exact intermediate_value_Ioo hlt.le P.continuous.continuousOn ⟨hlo, hhi⟩
  · exact intermediate_value_Ioo' hlt.le P.continuous.continuousOn ⟨hhi, hlo⟩

end CBetaE

end
