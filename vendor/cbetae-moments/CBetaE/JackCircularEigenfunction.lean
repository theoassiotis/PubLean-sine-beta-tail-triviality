/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularSpectralArithmetic

/-! # The general circular Jack eigenfunction for the original source polynomial -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Every actual source Jack polynomial satisfies the cleared circular
Laplace--Beltrami eigenfunction equation at its explicit spectral value. -/
theorem clearedCircularJackOperator_jackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    clearedCircularJackOperator delta (jackPolynomial delta hd top) =
      circularVandermonde n * MvPolynomial.C (jackCircularEigenvalue delta top) * jackPolynomial delta hd top := by
  by_cases hn : 2 ≤ n
  · rw [← circularSpectralExpression_eq_jackCircularEigenvalue delta top]
    exact clearedCircularJackOperator_source_spectralExpression hn hd top
  · cases n with
    | zero =>
      have ht : top = constantSignature 0 0 := by
        apply Subtype.ext
        funext i
        exact Fin.elim0 i
      rw [ht, jackCircularEigenvalue_rectangle]
      exact clearedCircularJackOperator_rectangle hd 0
    | succ n =>
      have hn0 : n = 0 := by omega
      subst n
      let L := top.val 0
      have ht : top = constantSignature 1 L := by
        apply Subtype.ext
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        rfl
      rw [ht, jackCircularEigenvalue_rectangle]
      exact clearedCircularJackOperator_rectangle hd L

/-- The ordinary polynomial circular operator has the same general source
eigenfunction, with no collision or generic-node hypothesis. -/
theorem circularJackOperator_jackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    circularJackOperator delta (symmetricJackPolynomial delta hd top) =
      MvPolynomial.C (jackCircularEigenvalue delta top) * jackPolynomial delta hd top := by
  apply (circularJackOperator_eigen_iff_cleared delta (jackCircularEigenvalue delta top) _).mpr
  exact clearedCircularJackOperator_jackPolynomial hd top

end CBetaE

end
