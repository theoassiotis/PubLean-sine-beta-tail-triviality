/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedSekiguchiDeterminant

/-! # The shifted difference eigenfunction equation from interpolation -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem eval_shiftedSekiguchiOperator_grid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (t : ℝ) (top target : Signature n) (hdeg : rowSum target.val ≤ rowSum top.val) :
    MvPolynomial.eval (signatureSpectralNode delta target)
        (shiftedSekiguchiOperator delta t (shiftedJackPolynomial delta hd top)).val =
      (∏ i : Fin n, (signatureSpectralNode delta target i + t)) *
        MvPolynomial.eval (signatureSpectralNode delta target) (shiftedJackPolynomial delta hd top).val := by
  let x := signatureSpectralNode delta target
  let p := shiftedJackPolynomial delta hd top
  let v := MvPolynomial.eval x (circularVandermonde n)
  have hv : v ≠ 0 := eval_circularVandermonde_spectral_ne_zero hd target
  have he := congrArg (MvPolynomial.eval x) (shiftedSekiguchiOperator_determinant delta t p)
  simp only [map_mul, map_sum] at he
  have hsum : (∑ s : Finset (Fin n), MvPolynomial.eval x (sekiguchiComplementFactor t s) *
      (MvPolynomial.eval x (shiftedCoefficientPolynomial delta s) * MvPolynomial.eval x (subsetShift s p.val))) =
      MvPolynomial.eval x (sekiguchiComplementFactor t ∅) *
        (MvPolynomial.eval x (shiftedCoefficientPolynomial delta ∅) * MvPolynomial.eval x (subsetShift ∅ p.val)) := by
    apply sum_eq_single ∅
    · intro s _ hs
      by_cases hlow : target.CanLowerSet s
      · rw [eval_subsetShift_spectral delta target s hlow]
        have hsize := target.rowSum_lowerSet_add_card s hlow
        have hcard : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        have hle : rowSum (target.lowerSet s hlow).val ≤ rowSum top.val := by omega
        have hne : target.lowerSet s hlow ≠ top := by
          intro hz
          rw [hz] at hsize
          omega
        rw [eval_shiftedJackPolynomial hd top _ hle, ite_eq_right hne, mul_zero, mul_zero]
      · rw [shiftedCoefficientPolynomial_eq_zero_of_not_canLowerSet delta target s hlow, zero_mul, mul_zero]
    · intro hn
      exact False.elim (hn (mem_univ _))
  have hshift : subsetShift (∅ : Finset (Fin n)) p.val = p.val := by
    simp only [subsetShift, notMem_empty, ite_false, sub_zero, MvPolynomial.aeval_X_left_apply]
  have hfactor : MvPolynomial.eval x (sekiguchiComplementFactor t ∅) = ∏ i : Fin n, (x i + t) := by
    simp only [sekiguchiComplementFactor, notMem_empty, ite_false, map_prod, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [hsum, shiftedCoefficientPolynomial_empty, hshift, hfactor] at he
  apply mul_left_cancel₀ hv
  calc
    _ = (∏ i : Fin n, (x i + t)) * (v * MvPolynomial.eval x p.val) := he
    _ = _ := by ring

/-- The genuine polynomial shifted operator has the full spectral product
on the uniquely characterized shifted source Jack family. -/
theorem shiftedSekiguchiOperator_eigenfunction {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (t : ℝ) (top : Signature n) :
    (shiftedSekiguchiOperator delta t (shiftedJackPolynomial delta hd top)).val =
      MvPolynomial.C (∏ i : Fin n, (signatureSpectralNode delta top i + t)) *
        (shiftedJackPolynomial delta hd top).val := by
  apply eq_of_signatureGrid hd _ _ (rowSum top.val)
    (shiftedSekiguchiOperator delta t (shiftedJackPolynomial delta hd top)).property
  · intro e
    rw [map_mul, MvPolynomial.rename_C, (shiftedJackPolynomial delta hd top).property e]
  · exact (totalDegree_shiftedSekiguchiOperator_le _ _ _).trans (totalDegree_shiftedJackPolynomial_le hd top)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simpa only [MvPolynomial.totalDegree_C, zero_add] using totalDegree_shiftedJackPolynomial_le hd top)
  · intro target ht
    rw [eval_shiftedSekiguchiOperator_grid hd t top target ht, map_mul, MvPolynomial.eval_C]
    by_cases he : target = top
    · rw [he]
    · rw [eval_shiftedJackPolynomial hd top target ht, ite_eq_right he, mul_zero, mul_zero]

end CBetaE

end
