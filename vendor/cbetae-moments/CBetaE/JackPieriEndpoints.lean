/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackDeterminantShift
public import CBetaE.TwoVariableJackSymmetry

/-! # The full-height elementary Pieri case and rectangular symmetry

These are endpoint cases. They do not assert the general elementary Pieri
rule or general-rank symmetry.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem esymm_fullHeight (n : ℕ) :
    MvPolynomial.esymm (Fin n) ℝ n = ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) := by
  unfold MvPolynomial.esymm
  have he : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [he, Finset.sum_singleton]

/-- Elementary Pieri for r=n: add one complete column, with coefficient exactly one. -/
theorem jackPolynomial_pieri_esymm_fullHeight {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    MvPolynomial.esymm (Fin n) ℝ n * jackPolynomial delta hd top =
      jackPolynomial delta hd (top.addConst 1) := by
  rw [esymm_fullHeight]
  exact jackPolynomial_pieri_fullHeight delta hd top

/-- Full-height rectangles are symmetric in arbitrary rank. -/
theorem isSymmetric_jackPolynomial_constantSignature {delta : ℝ} (hd : 0 < delta) (n L : ℕ) :
    (jackPolynomial delta hd (constantSignature n L)).IsSymmetric := by
  intro e
  rw [jackPolynomial_constantSignature hd]
  simp only [map_pow, map_prod, MvPolynomial.rename_X]
  exact congrArg (fun p : MvPolynomial (Fin n) ℝ => p ^ L)
    (Equiv.prod_comp e (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)))

/-- Permutation invariance also holds for the original complex evaluation in rank two. -/
theorem jackEvaluation_rankTwo_perm {delta : ℝ} (hd : 0 < delta) (top : Signature 2)
    (z : Fin 2 → ℂ) (e : Equiv.Perm (Fin 2)) :
    jackEvaluation delta hd top (z ∘ e) = jackEvaluation delta hd top z := by
  have h := congrArg (MvPolynomial.eval₂ Complex.ofRealHom z)
    (isSymmetric_jackPolynomial_rankTwo hd top e)
  simpa only [MvPolynomial.eval₂_rename, eval₂_jackPolynomial] using h

end CBetaE

end
