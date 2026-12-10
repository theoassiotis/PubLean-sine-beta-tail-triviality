/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OneBoxBranchingLinear
public import CBetaE.HomogeneousLastOne
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Polynomial one-box Pieri for the actual source Jack polynomials

The proof uses full coefficient compatibility, the checked branching recursion,
rank induction and injectivity of homogeneous specialization at one. General
symmetry and higher elementary Pieri are not hypotheses of this proof.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem lastOneHom_sum_X (n : ℕ) :
    lastOneHom n (∑ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)) =
      (∑ i : Fin n, (MvPolynomial.X i.rev : MvPolynomial (Fin n) ℝ)) + 1 := by
  rw [Fin.sum_univ_castSucc, map_add, map_sum, lastOneHom_X_last]
  simp only [lastOneHom_X_castSucc]

/-- Multiplication by the sum of variables adds one box, with the explicit
source-normalized hook coefficients, at every rank and positive parameter. -/
theorem jackPolynomial_pieri_oneBox {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) * jackPolynomial delta hd top =
      ∑ k : top.RaiseIndex, MvPolynomial.C (oneBoxHookProduct delta top k.val) *
        jackPolynomial delta hd k.raised := by
  induction n with
  | zero =>
    have : IsEmpty top.RaiseIndex := by
      unfold Signature.RaiseIndex
      infer_instance
    simp only [zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    have hsum : (∑ i : Fin (n + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum Finset.univ _ _ (fun i _ => MvPolynomial.isHomogeneous_X _ i)
    have hleft : ((∑ i : Fin (n + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)) *
        jackPolynomial delta hd top).IsHomogeneous (rowSum top.val + 1) := by
      simpa only [Nat.add_comm] using hsum.mul (isHomogeneous_jackPolynomial delta hd top)
    have hright : (∑ k : top.RaiseIndex, MvPolynomial.C (oneBoxHookProduct delta top k.val) *
        jackPolynomial delta hd k.raised).IsHomogeneous (rowSum top.val + 1) := by
      apply MvPolynomial.IsHomogeneous.sum Finset.univ _ _
      intro k _
      have h := (isHomogeneous_jackPolynomial delta hd k.raised).C_mul
        (oneBoxHookProduct delta top k.val)
      simpa only [Signature.RaiseIndex.raised, Signature.rowSum_raise] using h
    apply homogeneous_eq_of_lastOne hleft hright
    rw [map_mul, lastOneHom_sum_X, lastOneHom_jackPolynomial, map_sum]
    simp only [map_mul, lastOneHom_C, lastOneHom_jackPolynomial]
    let f : Signature n → MvPolynomial (Fin n) ℝ := fun mu =>
      MvPolynomial.rename Fin.rev (jackPolynomial delta hd mu)
    let s : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i.rev
    have hcompat := oneBox_branching_test hd top f
    simp only [MvPolynomial.smul_eq_C_mul] at hcompat
    have hih (row : LowerSignature top) :
        (∑ k : row.val.RaiseIndex, MvPolynomial.C (oneBoxHookProduct delta row.val k.val) *
          f k.raised) = s * f row.val := by
      have h := congrArg (MvPolynomial.rename (Fin.rev : Fin n → Fin n)) (ih row.val)
      simpa only [map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, f, s] using h.symm
    change (s + 1) *
      (∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) * f row.val) =
      ∑ k : top.RaiseIndex, MvPolynomial.C (oneBoxHookProduct delta top k.val) *
        ∑ row : LowerSignature k.raised, MvPolynomial.C (branchingProduct delta row.val.val k.raised.val) * f row.val
    rw [hcompat]
    simp_rw [hih]
    have hfactor : (∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) *
        (s * f row.val)) =
        s * ∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) * f row.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro row _
      ring
    rw [hfactor]
    ring

/-- The same source Pieri theorem in elementary-symmetric notation. -/
theorem jackPolynomial_pieri_esymm_one {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    MvPolynomial.esymm (Fin n) ℝ 1 * jackPolynomial delta hd top =
      ∑ k : top.RaiseIndex, MvPolynomial.C (oneBoxHookProduct delta top k.val) *
        jackPolynomial delta hd k.raised := by
  rw [MvPolynomial.esymm_one]
  exact jackPolynomial_pieri_oneBox delta hd top

end CBetaE

end
