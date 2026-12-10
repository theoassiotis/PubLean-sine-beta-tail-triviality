/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedHighestComponent

/-! # The source Jack polynomial is the highest component of the shifted family -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The construction has the actual branching-defined Jack polynomial as
its highest homogeneous part; no comparison-family identification is assumed. -/
theorem homogeneousComponent_shiftedJackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    MvPolynomial.homogeneousComponent (rowSum top.val) (shiftedJackPolynomial delta hd top).val =
      jackPolynomial delta hd top := by
  suffices ∀ m, ∀ lam : Signature n, lam.pieriWeight = m →
      MvPolynomial.homogeneousComponent (rowSum lam.val) (shiftedJackPolynomial delta hd lam).val =
        jackPolynomial delta hd lam from this _ top rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lam hweight
    by_cases hcol : lam.columnSupport.Nonempty
    · have hp := ih lam.columnPredecessor.pieriWeight
        (by rw [← hweight]; exact lam.columnPredecessor_weight_lt hcol) lam.columnPredecessor rfl
      have hsize : rowSum lam.val = lam.columnSupport.card + rowSum lam.columnPredecessor.val := by
        simpa only [Signature.raised_columnStrip, Nat.add_comm] using lam.columnStrip.rowSum_raised
      let hc : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
        MvPolynomial.homogeneousComponent (rowSum lam.val)
      have ha : hc (shiftedElementaryOperator delta lam.columnSupport.card
          (shiftedJackPolynomial delta hd lam.columnPredecessor)).val =
          MvPolynomial.esymm (Fin n) ℝ lam.columnSupport.card * jackPolynomial delta hd lam.columnPredecessor := by
        dsimp only [hc]
        rw [hsize, homogeneousComponent_shiftedElementaryOperator delta _ _ _
          (totalDegree_shiftedJackPolynomial_le hd _), hp]
      have he := congrArg (fun q : MvPolynomial.symmetricSubalgebra (Fin n) ℝ => hc q.val)
        (shiftedJackPolynomial_recursion delta hd lam hcol)
      simp only [Subalgebra.coe_sub, map_sub] at he
      have hsum : ((∑ s : lam.columnPredecessor.StripIndex lam.columnSupport.card,
          if s = lam.columnStrip then 0 else
            stripHookProduct delta lam.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised) :
            MvPolynomial.symmetricSubalgebra (Fin n) ℝ).val =
        ∑ s : lam.columnPredecessor.StripIndex lam.columnSupport.card,
          (if s = lam.columnStrip then 0 else
            stripHookProduct delta lam.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised).val :=
        map_sum (MvPolynomial.symmetricSubalgebra (Fin n) ℝ).val _ _
      rw [hsum, map_sum, ha] at he
      have ho (s : lam.columnPredecessor.StripIndex lam.columnSupport.card) :
          hc (if s = lam.columnStrip then 0 else
            stripHookProduct delta lam.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised).val =
          if s = lam.columnStrip then 0 else
            MvPolynomial.C (stripHookProduct delta lam.columnPredecessor s.val) * jackPolynomial delta hd s.raised := by
        by_cases hs : s = lam.columnStrip
        · simp only [hs, ite_true, Subalgebra.coe_zero, map_zero]
        · simp only [hs, ite_false, Subalgebra.coe_smul]
          change hc (stripHookProduct delta lam.columnPredecessor s.val •
            (shiftedJackPolynomial delta hd s.raised).val) = _
          rw [← MvPolynomial.C_mul', MvPolynomial.homogeneousComponent_C_mul]
          have hi := ih s.raised.pieriWeight
            (by rw [← hweight]; exact lam.other_columnStrip_weight_lt s hs) s.raised rfl
          have hsz : rowSum s.raised.val = rowSum lam.val := by rw [s.rowSum_raised, hsize, Nat.add_comm]
          rw [hsz] at hi
          rw [hi]
      simp_rw [ho] at he
      rw [jackPolynomial_pieri_esymm delta hd, ← sum_sub_distrib, sum_eq_single lam.columnStrip] at he
      · simp only [ite_true, sub_zero, Signature.raised_columnStrip] at he
        have hu : stripHookProduct delta lam.columnPredecessor lam.columnStrip.val = 1 :=
          lam.stripHookProduct_columnSupport delta
        rw [hu, MvPolynomial.C_1, one_mul] at he
        exact he
      · intro s _ hs
        rw [ite_eq_right hs, sub_self]
      · intro hn
        exact False.elim (hn (mem_univ _))
    · have hz : lam = constantSignature n 0 := by
        apply Subtype.ext
        funext i
        have hi : i ∉ lam.columnSupport := fun hi => hcol ⟨i, hi⟩
        have hn : ¬ 0 < lam.val i := by simpa only [Signature.mem_columnSupport] using hi
        change lam.val i = 0
        omega
      rw [hz, shiftedJackPolynomial_zero, jackPolynomial_constantSignature hd]
      simp only [rowSum, constantSignature, sum_const_zero, Subalgebra.coe_one, pow_zero]
      exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _)

theorem totalDegree_shiftedJackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) : (shiftedJackPolynomial delta hd top).val.totalDegree = rowSum top.val := by
  apply le_antisymm (totalDegree_shiftedJackPolynomial_le hd top)
  by_contra h
  have hz := MvPolynomial.homogeneousComponent_eq_zero (rowSum top.val)
    (shiftedJackPolynomial delta hd top).val (lt_of_not_ge h)
  rw [homogeneousComponent_shiftedJackPolynomial hd top] at hz
  exact jackPolynomial_ne_zero delta hd top hz

end CBetaE

end
