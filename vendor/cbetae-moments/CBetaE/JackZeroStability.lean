/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignaturePadding

/-! # Stability of the source Jack polynomial under a trailing zero variable -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Substitute zero for the final variable and retain all preceding variables. -/
noncomputable def setLastVariableZero (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ →+* MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)

@[simp] theorem setLastVariableZero_C (n : ℕ) (c : ℝ) :
    setLastVariableZero n (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem setLastVariableZero_last (n : ℕ) :
    setLastVariableZero n (MvPolynomial.X (Fin.last n)) = 0 := by
  simp only [setLastVariableZero, MvPolynomial.eval₂Hom_X', Fin.lastCases_last]

@[simp] theorem setLastVariableZero_rename {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    setLastVariableZero n (MvPolynomial.rename Fin.castSucc p) = p := by
  unfold setLastVariableZero
  rw [MvPolynomial.eval₂Hom_rename]
  have he : (Fin.lastCases 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℝ) ∘ Fin.castSucc =
      MvPolynomial.X := by
    funext i
    simp only [Function.comp_apply, Fin.lastCases_castSucc]
  rw [he]
  exact MvPolynomial.eval₂_eta p

/-- Polynomial stability, with no positivity or nonzero-variable restriction. -/
theorem jackPolynomial_snocZero {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    setLastVariableZero n (jackPolynomial delta hd top.snocZero) = jackPolynomial delta hd top := by
  rw [jackPolynomial_branching, map_sum]
  rw [Finset.sum_eq_single (zeroLowerSignature top)]
  · simp only [map_mul, map_pow, setLastVariableZero_C, setLastVariableZero_rename,
      setLastVariableZero_last]
    have hw : branchingProduct delta top.val top.snocZero.val = 1 := by
      simpa only [Signature.dropLast_snocZero] using branchingProduct_dropLast top.snocZero hd
    change MvPolynomial.C (branchingProduct delta top.val top.snocZero.val) *
      jackPolynomial delta hd top * (0 : MvPolynomial (Fin n) ℝ) ^
        (rowSum top.snocZero.val - rowSum top.val) = _
    rw [hw, Signature.rowSum_snocZero, Nat.sub_self, pow_zero, map_one, one_mul, mul_one]
  · intro mu _ hne
    have hdeg : rowSum top.snocZero.val - rowSum mu.val.val ≠ 0 :=
      fun h => hne (lower_eq_of_zero_increment mu h)
    simp only [map_mul, map_pow, setLastVariableZero_last, zero_pow hdeg, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- A positive final part forces vanishing when the final variable is zero. -/
theorem jackPolynomial_setLastZero_eq_zero {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature (n + 1)) (ht : top.val (Fin.last n) ≠ 0) :
    setLastVariableZero n (jackPolynomial delta hd top) = 0 := by
  rw [jackPolynomial_branching, map_sum]
  apply Finset.sum_eq_zero
  intro mu _
  have hle : rowSum mu.val.val ≤ ∑ i : Fin n, top.val i.castSucc :=
    Finset.sum_le_sum fun i _ => (mu.property i).2
  have hs : rowSum top.val = (∑ i : Fin n, top.val i.castSucc) + top.val (Fin.last n) :=
    Fin.sum_univ_castSucc top.val
  have hdeg : rowSum top.val - rowSum mu.val.val ≠ 0 := by omega
  simp only [map_mul, map_pow, setLastVariableZero_last, zero_pow hdeg, mul_zero]

/-- Full last-variable specialisation: remove a zero part, or vanish. -/
theorem jackPolynomial_setLastZero {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature (n + 1)) :
    setLastVariableZero n (jackPolynomial delta hd top) =
      if top.val (Fin.last n) = 0 then jackPolynomial delta hd top.dropLast else 0 := by
  by_cases ht : top.val (Fin.last n) = 0
  · rw [ite_eq_left ht]
    have he : top.dropLast.snocZero = top := by
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Signature.snocZero_last, ht]
      · exact Signature.snocZero_castSucc top.dropLast i
    rw [← he, jackPolynomial_snocZero]
    rw [Signature.dropLast_snocZero]
  · rw [ite_eq_right ht]
    exact jackPolynomial_setLastZero_eq_zero delta hd top ht

/-- The original source evaluation is stable when both top and variables are padded by zero. -/
theorem jackEvaluation_snocZero {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (z : Fin n → ℂ) :
    jackEvaluation delta hd top.snocZero (Fin.snoc z 0) = jackEvaluation delta hd top z := by
  have he : (MvPolynomial.eval₂Hom Complex.ofRealHom z).comp (setLastVariableZero n) =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Fin.snoc z 0) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, setLastVariableZero_C, MvPolynomial.eval₂Hom_C]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [RingHom.comp_apply, setLastVariableZero_last, map_zero,
          MvPolynomial.eval₂Hom_X', Fin.snoc_last]
      · simp only [RingHom.comp_apply, setLastVariableZero, MvPolynomial.eval₂Hom_X',
          Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have h := congrArg (MvPolynomial.eval₂Hom Complex.ofRealHom z) (jackPolynomial_snocZero delta hd top)
  change ((MvPolynomial.eval₂Hom Complex.ofRealHom z).comp (setLastVariableZero n))
      (jackPolynomial delta hd top.snocZero) = _ at h
  rw [he] at h
  simpa only [MvPolynomial.coe_eval₂Hom, eval₂_jackPolynomial] using h

end CBetaE

end
