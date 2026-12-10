/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PolynomialZeroFaces
public import CBetaE.JackDeterminantShift

/-! # Rank and degree reductions of the signature spectral grid -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem Signature.rowSum_addConst {n : ℕ} (top : Signature n) (c : ℕ) :
    rowSum (top.addConst c).val = rowSum top.val + n * c := by
  simp only [rowSum, Signature.addConst, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem signatureSpectralNode_addConst {n : ℕ} (delta : ℝ) (top : Signature n) (c : ℕ) :
    signatureSpectralNode delta (top.addConst c) = fun i => signatureSpectralNode delta top i + c := by
  funext i
  simp only [signatureSpectralNode, Signature.addConst, Nat.cast_add]
  ring

theorem signatureSpectralNode_snocZero {n : ℕ} (delta : ℝ) (top : Signature n) :
    signatureSpectralNode delta top.snocZero =
      Fin.snoc (fun i => signatureSpectralNode delta top i + delta) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [signatureSpectralNode, Signature.snocZero_last, Nat.cast_zero, Fin.val_last,
      Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero, Fin.snoc_last]
  · simp only [signatureSpectralNode, Signature.snocZero_castSucc, Fin.val_castSucc, Fin.snoc_castSucc]
    have he : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring

theorem signatureSpectralNode_addConst_one_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) : 0 < signatureSpectralNode delta (top.addConst 1) i := by
  dsimp only [signatureSpectralNode, Signature.addConst]
  positivity

theorem eval_grid_zeroFace_translation {n : ℕ} (delta : ℝ) (top : Signature n)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (signatureSpectralNode delta top)
        (polynomialTranslation n delta (setLastVariableZero n p)) =
      MvPolynomial.eval (signatureSpectralNode delta top.snocZero) p := by
  rw [eval_polynomialTranslation, eval_setLastVariableZero, signatureSpectralNode_snocZero]

theorem eval_grid_addConst_one_translation {n : ℕ} (delta : ℝ) (top : Signature n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (signatureSpectralNode delta top) (polynomialTranslation n 1 p) =
      MvPolynomial.eval (signatureSpectralNode delta (top.addConst 1)) p := by
  rw [eval_polynomialTranslation, signatureSpectralNode_addConst]
  simp only [Nat.cast_one]

end CBetaE

end
