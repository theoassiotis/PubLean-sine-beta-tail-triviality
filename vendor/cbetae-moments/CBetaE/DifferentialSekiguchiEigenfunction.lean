/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DifferentialSekiguchiOperator

/-! # Differential Sekiguchi eigenfunctions for the original source Jack family -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem symmetricHomogeneousComponent_shiftedJackPolynomial {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) :
    symmetricHomogeneousComponent (rowSum top.val) (shiftedJackPolynomial delta hd top) =
      symmetricJackPolynomial delta hd top := by
  apply Subtype.ext
  exact homogeneousComponent_shiftedJackPolynomial hd top

/-- The actual branching-defined source Jack polynomial is an eigenfunction
of the differential Sekiguchi family, for every real spectral parameter. -/
theorem differentialSekiguchiOperator_eigenfunction {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (t : ℝ) (top : Signature n) :
    (differentialSekiguchiOperator delta t (symmetricJackPolynomial delta hd top)).val =
      MvPolynomial.C (∏ i : Fin n, (signatureSpectralNode delta top i + t)) * jackPolynomial delta hd top := by
  have he := congrArg (MvPolynomial.homogeneousComponent (rowSum top.val))
    (shiftedSekiguchiOperator_eigenfunction hd t top)
  rw [homogeneousComponent_shiftedSekiguchiOperator delta t _ _ (totalDegree_shiftedJackPolynomial_le hd top),
    symmetricHomogeneousComponent_shiftedJackPolynomial hd top, MvPolynomial.homogeneousComponent_C_mul,
    homogeneousComponent_shiftedJackPolynomial hd top] at he
  exact he

theorem differentialSekiguchiOperator_isHomogeneous {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (d : ℕ) (hp : p.val.IsHomogeneous d) :
    (differentialSekiguchiOperator delta t p).val.IsHomogeneous d := by
  have hq : symmetricHomogeneousComponent d p = p := by
    apply Subtype.ext
    exact MvPolynomial.homogeneousComponent_eq_self hp
  have he := homogeneousComponent_shiftedSekiguchiOperator delta t p d hp.totalDegree_le
  rw [hq] at he
  rw [← he]
  exact MvPolynomial.homogeneousComponent_isHomogeneous _ _

end CBetaE

end
