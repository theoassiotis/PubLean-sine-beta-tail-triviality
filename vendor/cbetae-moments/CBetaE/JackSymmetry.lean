/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackElementaryPieri
public import CBetaE.SignaturePieriOrder
public import CBetaE.PrefixJackPatterns
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Permutation symmetry of the actual Jack branching polynomials

First-column Pieri has unit coefficient at the target signature. Every
other strip, and the column predecessor itself, has smaller positive row
weight. Strong induction therefore proves symmetry without assuming any
Jack identity beyond the already checked elementary Pieri rule.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The branching-defined Jack polynomial is invariant under every variable
permutation, for every rank and every positive parameter. -/
theorem isSymmetric_jackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    (jackPolynomial delta hd top).IsSymmetric := by
  suffices ∀ m, ∀ lam : Signature n, lam.pieriWeight = m →
      (jackPolynomial delta hd lam).IsSymmetric from this _ top rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lam hweight
    by_cases hcol : lam.columnSupport.Nonempty
    · have hpred := ih lam.columnPredecessor.pieriWeight
        (by rw [← hweight]; exact lam.columnPredecessor_weight_lt hcol)
        lam.columnPredecessor rfl
      have hother (s : lam.columnPredecessor.StripIndex lam.columnSupport.card)
          (hs : s ≠ lam.columnStrip) : (jackPolynomial delta hd s.raised).IsSymmetric :=
        ih s.raised.pieriWeight (by rw [← hweight]; exact lam.other_columnStrip_weight_lt s hs)
          s.raised rfl
      intro e
      have hp := jackPolynomial_pieri_esymm delta hd lam.columnPredecessor lam.columnSupport.card
      have hr := congrArg (MvPolynomial.rename e) hp
      rw [map_mul, MvPolynomial.rename_esymm, hpred e, hp] at hr
      simp only [map_sum, map_mul, MvPolynomial.rename_C] at hr
      have hdiff : (∑ s : lam.columnPredecessor.StripIndex lam.columnSupport.card,
          (MvPolynomial.C (stripHookProduct delta lam.columnPredecessor s.val) *
              MvPolynomial.rename e (jackPolynomial delta hd s.raised) -
            MvPolynomial.C (stripHookProduct delta lam.columnPredecessor s.val) *
              jackPolynomial delta hd s.raised)) = 0 := by
        rw [sum_sub_distrib, ← hr, sub_self]
      rw [sum_eq_single lam.columnStrip] at hdiff
      · have hc : stripHookProduct delta lam.columnPredecessor lam.columnStrip.val = 1 :=
          lam.stripHookProduct_columnSupport delta
        simpa only [Signature.raised_columnStrip, hc, MvPolynomial.C_1, one_mul] using sub_eq_zero.mp hdiff
      · intro s _ hs
        rw [hother s hs e, sub_self]
      · intro hs
        exact False.elim (hs (mem_univ _))
    · have hzero : lam = constantSignature n 0 := by
        apply Subtype.ext
        funext i
        have hi : i ∉ lam.columnSupport := fun hi => hcol ⟨i, hi⟩
        have hz : ¬ 0 < lam.val i := by simpa only [Signature.mem_columnSupport] using hi
        change lam.val i = 0
        omega
      rw [hzero, jackPolynomial_constantSignature hd]
      intro e
      simp only [pow_zero, map_one]

/-- The original complex branching evaluation has the same permutation symmetry. -/
theorem jackEvaluation_perm {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n)
    (z : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    jackEvaluation delta hd top (z ∘ e) = jackEvaluation delta hd top z := by
  have h := congrArg (MvPolynomial.eval₂ Complex.ofRealHom z)
    (isSymmetric_jackPolynomial hd top e)
  simpa only [MvPolynomial.eval₂_rename, eval₂_jackPolynomial] using h

end CBetaE

end
