/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignatureGridReduction

/-! # Unisolvence of the positive-parameter symmetric signature grid -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- A symmetric polynomial of degree at most d is determined by its values
at the signature spectral nodes of size at most d. -/
theorem eq_zero_of_signatureGrid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hsym : p.IsSymmetric) (hdegree : p.totalDegree ≤ d)
    (hzero : ∀ top : Signature n, rowSum top.val ≤ d →
      MvPolynomial.eval (signatureSpectralNode delta top) p = 0) : p = 0 := by
  suffices ∀ m, ∀ n d, n + d = m → ∀ p : MvPolynomial (Fin n) ℝ,
      p.IsSymmetric → p.totalDegree ≤ d →
      (∀ top : Signature n, rowSum top.val ≤ d → MvPolynomial.eval (signatureSpectralNode delta top) p = 0) →
      p = 0 from this _ n d rfl p hsym hdegree hzero
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n d hsize p hsym hdegree hzero
    cases n with
    | zero =>
      have hc := MvPolynomial.eq_C_of_isEmpty p
      have hz := hzero (constantSignature 0 0) (by simp [rowSum])
      rw [hc, MvPolynomial.eval_C] at hz
      rw [hc, hz, MvPolynomial.C_0]
    | succ n =>
      by_cases hpzero : p = 0
      · exact hpzero
      have hface : polynomialTranslation n delta (setLastVariableZero n p) = 0 := by
        apply ih (n + d) (by omega) n d rfl
        · exact isSymmetric_polynomialTranslation _ _ (isSymmetric_setLastVariableZero p hsym)
        · exact (totalDegree_polynomialTranslation_le _ _).trans
            ((totalDegree_setLastVariableZero_le p).trans hdegree)
        · intro top ht
          rw [eval_grid_zeroFace_translation]
          exact hzero top.snocZero (by simpa only [Signature.rowSum_snocZero] using ht)
      have hlast : setLastVariableZero n p = 0 := by
        apply polynomialTranslation_injective n delta
        rw [hface, map_zero]
      obtain ⟨q, hq⟩ := coordinateProduct_dvd_of_setLastVariableZero_eq_zero p hsym hlast
      have hqne : q ≠ 0 := by
        intro hz
        exact hpzero (by rw [hq, hz, mul_zero])
      have hqdegree : p.totalDegree = (n + 1) + q.totalDegree := by
        rw [hq, MvPolynomial.totalDegree_mul_of_isDomain (coordinateProduct_ne_zero _) hqne,
          totalDegree_coordinateProduct]
      have hn : n + 1 ≤ d := by omega
      have hqd : q.totalDegree ≤ d - (n + 1) := by omega
      have hqsym := isSymmetric_of_coordinateProduct_mul p q hsym hq
      have hshiftzero : polynomialTranslation (n + 1) 1 q = 0 := by
        apply ih ((n + 1) + (d - (n + 1))) (by omega) (n + 1) (d - (n + 1)) rfl
        · exact isSymmetric_polynomialTranslation 1 q hqsym
        · exact (totalDegree_polynomialTranslation_le 1 q).trans hqd
        · intro top ht
          rw [eval_grid_addConst_one_translation]
          have htdeg : rowSum (top.addConst 1).val ≤ d := by
            rw [Signature.rowSum_addConst, mul_one]
            omega
          have he := congrArg (MvPolynomial.eval (signatureSpectralNode delta (top.addConst 1))) hq
          rw [hzero _ htdeg, map_mul] at he
          have hprod : MvPolynomial.eval (signatureSpectralNode delta (top.addConst 1))
              (∏ i : Fin (n + 1), MvPolynomial.X i) ≠ 0 := by
            rw [map_prod]
            apply prod_ne_zero_iff.mpr
            intro i _
            rw [MvPolynomial.eval_X]
            exact ne_of_gt (signatureSpectralNode_addConst_one_pos hd top i)
          exact (mul_eq_zero.mp he.symm).resolve_left hprod
      have hqzero : q = 0 := by
        apply polynomialTranslation_injective (n + 1) 1
        rw [hshiftzero, map_zero]
      exact False.elim (hqne hqzero)

theorem eq_of_signatureGrid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (p q : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (hpd : p.totalDegree ≤ d) (hqd : q.totalDegree ≤ d)
    (he : ∀ top : Signature n, rowSum top.val ≤ d →
      MvPolynomial.eval (signatureSpectralNode delta top) p =
        MvPolynomial.eval (signatureSpectralNode delta top) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_signatureGrid hd (p - q) d
  · intro e
    rw [map_sub, hp e, hq e]
  · exact (MvPolynomial.totalDegree_sub p q).trans (max_le hpd hqd)
  · intro top ht
    rw [map_sub, he top ht, sub_self]

/-- The proved grid data and degree bound uniquely characterize the actual
recursive shifted Jack polynomial on the symmetric polynomial domain. -/
theorem shiftedJackPolynomial_unique {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (hpd : p.totalDegree ≤ rowSum top.val)
    (hvalues : ∀ mu : Signature n, rowSum mu.val ≤ rowSum top.val →
      MvPolynomial.eval (signatureSpectralNode delta mu) p =
        if mu = top then shiftedHookNormalization delta top else 0) :
    p = (shiftedJackPolynomial delta hd top).val := by
  apply eq_of_signatureGrid hd p _ (rowSum top.val) hp
    (shiftedJackPolynomial delta hd top).property hpd (totalDegree_shiftedJackPolynomial_le hd top)
  intro mu hmu
  rw [hvalues mu hmu, eval_shiftedJackPolynomial hd top mu hmu]

end CBetaE

end
