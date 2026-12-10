/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedGridPredecessors

/-! # Constructing the shifted source family by first-column Pieri recursion

The existing well-founded Pieri weight makes this an actual finite recursive
polynomial construction. Its interpolation and highest-component theorems
remain separate proof obligations; they are not inputs to the definition.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Dehomogenize the actual source Pieri recursion using the proved polynomial
shifted elementary operators. The unit first-column coefficient isolates
the target at each recursive step. -/
noncomputable def shiftedJackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  if _hcol : top.columnSupport.Nonempty then
    shiftedElementaryOperator delta top.columnSupport.card
        (shiftedJackPolynomial delta hd top.columnPredecessor) -
      ∑ s : top.columnPredecessor.StripIndex top.columnSupport.card,
        if hs : s = top.columnStrip then 0 else
          stripHookProduct delta top.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised
  else 1
termination_by top.pieriWeight
decreasing_by
  · exact top.columnPredecessor_weight_lt _hcol
  · exact top.other_columnStrip_weight_lt s hs

theorem shiftedJackPolynomial_recursion {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n)
    (hcol : top.columnSupport.Nonempty) :
    shiftedJackPolynomial delta hd top =
      shiftedElementaryOperator delta top.columnSupport.card
          (shiftedJackPolynomial delta hd top.columnPredecessor) -
        ∑ s : top.columnPredecessor.StripIndex top.columnSupport.card,
          if s = top.columnStrip then 0 else
            stripHookProduct delta top.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised := by
  rw [shiftedJackPolynomial, dite_eq_left hcol]
  simp only [dite_eq_ite]

theorem shiftedJackPolynomial_zero (n : ℕ) (delta : ℝ) (hd : 0 < delta) :
    shiftedJackPolynomial delta hd (constantSignature n 0) = 1 := by
  have hc : ¬ (constantSignature n 0).columnSupport.Nonempty := by
    simp only [Signature.columnSupport, constantSignature, lt_self_iff_false, filter_false,
      Finset.not_nonempty_empty, not_false_eq_true]
  rw [shiftedJackPolynomial, dite_eq_right hc]

end CBetaE

end
