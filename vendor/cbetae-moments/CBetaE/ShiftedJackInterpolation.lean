/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedGridAction

/-! # Interpolation values of the recursively constructed shifted Jack family -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The shifted source polynomial vanishes at every other signature grid
point of no larger degree, and has the explicit positive hook value at its
own point. This is proved from its terminating recursion, not assumed. -/
theorem eval_shiftedJackPolynomial {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top target : Signature n) (hdeg : rowSum target.val ≤ rowSum top.val) :
    MvPolynomial.eval (signatureSpectralNode delta target) (shiftedJackPolynomial delta hd top).val =
      if target = top then shiftedHookNormalization delta top else 0 := by
  suffices ∀ m, ∀ lam : Signature n, lam.pieriWeight = m →
      ∀ tau : Signature n, rowSum tau.val ≤ rowSum lam.val →
        MvPolynomial.eval (signatureSpectralNode delta tau) (shiftedJackPolynomial delta hd lam).val =
          if tau = lam then shiftedHookNormalization delta lam else 0 from
    this _ top rfl target hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lam hweight tau hdegree
    by_cases hcol : lam.columnSupport.Nonempty
    · have hpred := ih lam.columnPredecessor.pieriWeight
        (by rw [← hweight]; exact lam.columnPredecessor_weight_lt hcol)
        lam.columnPredecessor rfl
      have hother (s : lam.columnPredecessor.StripIndex lam.columnSupport.card)
          (hs : s ≠ lam.columnStrip) :=
        ih s.raised.pieriWeight
          (by rw [← hweight]; exact lam.other_columnStrip_weight_lt s hs) s.raised rfl
      have hsize : rowSum lam.val = rowSum lam.columnPredecessor.val + lam.columnSupport.card := by
        simpa only [Signature.raised_columnStrip] using lam.columnStrip.rowSum_raised
      let ev : MvPolynomial.symmetricSubalgebra (Fin n) ℝ →+* ℝ :=
        (MvPolynomial.eval (signatureSpectralNode delta tau)).comp
          (MvPolynomial.symmetricSubalgebra (Fin n) ℝ).val.toRingHom
      have hev (c : ℝ) (q : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
          ev (c • q) = c * ev q := by
        change MvPolynomial.eval (signatureSpectralNode delta tau) (c • q.val) = _
        rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]
        rfl
      have ha := eval_shiftedElementaryOperator_grid hd lam.columnPredecessor tau
        lam.columnSupport.card (shiftedJackPolynomial delta hd lam.columnPredecessor) hpred
        (by omega)
      have he := congrArg ev (shiftedJackPolynomial_recursion delta hd lam hcol)
      simp only [map_sub, map_sum] at he
      change ev (shiftedJackPolynomial delta hd lam) = _ at he
      change ev (shiftedElementaryOperator delta lam.columnSupport.card
        (shiftedJackPolynomial delta hd lam.columnPredecessor)) = _ at ha
      rw [ha] at he
      have ho (s : lam.columnPredecessor.StripIndex lam.columnSupport.card) :
          ev (if s = lam.columnStrip then 0 else
            stripHookProduct delta lam.columnPredecessor s.val • shiftedJackPolynomial delta hd s.raised) =
          if s = lam.columnStrip then 0 else
            if s.raised = tau then
              stripHookProduct delta lam.columnPredecessor s.val * shiftedHookNormalization delta tau else 0 := by
        by_cases hs : s = lam.columnStrip
        · simp only [hs, ite_true, map_zero]
        · simp only [hs, ite_false, hev]
          have hle : rowSum tau.val ≤ rowSum s.raised.val := by rw [s.rowSum_raised]; omega
          have hi := hother s hs tau hle
          change ev (shiftedJackPolynomial delta hd s.raised) = _ at hi
          rw [hi]
          by_cases ht : s.raised = tau
          · simp only [ht, ite_true]
          · have hne : tau ≠ s.raised := Ne.symm ht
            simp only [ht, hne, ite_false, mul_zero]
      simp_rw [ho] at he
      rw [← sum_sub_distrib, sum_eq_single lam.columnStrip] at he
      · simp only [ite_true, sub_zero, Signature.raised_columnStrip] at he
        have hc : stripHookProduct delta lam.columnPredecessor lam.columnStrip.val = 1 :=
          lam.stripHookProduct_columnSupport delta
        rw [hc, one_mul] at he
        change ev (shiftedJackPolynomial delta hd lam) = _
        rw [he]
        by_cases ht : tau = lam
        · simp only [ht, ite_true]
        · simp only [ht, Ne.symm ht, ite_false]
      · intro s _ hs
        rw [ite_eq_right hs, sub_self]
      · intro hn
        exact False.elim (hn (mem_univ _))
    · have hzero : lam = constantSignature n 0 := by
        apply Subtype.ext
        funext i
        have hi : i ∉ lam.columnSupport := fun hi => hcol ⟨i, hi⟩
        have hz : ¬ 0 < lam.val i := by simpa only [Signature.mem_columnSupport] using hi
        change lam.val i = 0
        omega
      have ht : tau = constantSignature n 0 := by
        have hz : rowSum tau.val = 0 := Nat.eq_zero_of_le_zero (by
          simpa only [hzero, rowSum, constantSignature, sum_const_zero] using hdegree)
        apply Subtype.ext
        funext i
        have hi := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset (Fin n))) => Nat.zero_le (tau.val j))).mp hz i (mem_univ i)
        exact hi
      rw [hzero, ht, shiftedJackPolynomial_zero]
      simp only [Subalgebra.coe_one, map_one, ite_true, shiftedHookNormalization_zero]

theorem eval_shiftedJackPolynomial_self {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    MvPolynomial.eval (signatureSpectralNode delta top) (shiftedJackPolynomial delta hd top).val =
      shiftedHookNormalization delta top := by
  rw [eval_shiftedJackPolynomial hd top top le_rfl, ite_eq_left rfl]

theorem shiftedJackPolynomial_ne_zero {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) : (shiftedJackPolynomial delta hd top).val ≠ 0 := by
  intro h
  have he := eval_shiftedJackPolynomial_self hd top
  rw [h, map_zero] at he
  exact (ne_of_gt (shiftedHookNormalization_pos hd top)) he.symm

end CBetaE

end
