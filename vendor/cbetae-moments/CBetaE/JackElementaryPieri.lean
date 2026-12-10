/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.StripBranchingLinear
public import CBetaE.ElementaryLastOne

/-! # Elementary vertical-strip Pieri for the actual branching polynomials

All degrees and ranks are included. The proof derives the polynomial rule
from full source branching compatibility by rank induction, elementary
last-variable specialization and homogeneous reconstruction. No symmetry,
dual Cauchy or additional external input is assumed.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem jackPolynomial_pieri_esymm_zero {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    MvPolynomial.esymm (Fin n) ℝ 0 * jackPolynomial delta hd top =
      ∑ s : top.StripIndex 0, MvPolynomial.C (stripHookProduct delta top s.val) *
        jackPolynomial delta hd s.raised := by
  have : Subsingleton (top.StripIndex 0) :=
    ⟨fun a b => (Signature.StripIndex.eq_empty a).trans (Signature.StripIndex.eq_empty b).symm⟩
  rw [Fintype.sum_subsingleton _ (Signature.StripIndex.empty top), Signature.StripIndex.raised_empty]
  simp only [MvPolynomial.esymm_zero, one_mul,
    Signature.StripIndex.empty, stripHookProduct_empty, MvPolynomial.C_1, one_mul]

theorem jackPolynomial_pieri_esymm {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) (r : ℕ) :
    MvPolynomial.esymm (Fin n) ℝ r * jackPolynomial delta hd top =
      ∑ s : top.StripIndex r, MvPolynomial.C (stripHookProduct delta top s.val) *
        jackPolynomial delta hd s.raised := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => exact jackPolynomial_pieri_esymm_zero delta hd top
    | succ r =>
      have : IsEmpty (top.StripIndex (r + 1)) := by
        refine ⟨fun s => ?_⟩
        have hle := Finset.card_le_card (Finset.subset_univ s.val)
        rw [Finset.card_univ, Fintype.card_fin, s.property.1] at hle
        omega
      have he : MvPolynomial.esymm (Fin 0) ℝ (r + 1) = 0 := by
        unfold MvPolynomial.esymm
        have hz : (Finset.univ : Finset (Fin 0)).powersetCard (r + 1) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
        rw [hz, Finset.sum_empty]
      simp only [he, zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    cases r with
    | zero => exact jackPolynomial_pieri_esymm_zero delta hd top
    | succ r =>
      have hleft : (MvPolynomial.esymm (Fin (n + 1)) ℝ (r + 1) *
          jackPolynomial delta hd top).IsHomogeneous (rowSum top.val + (r + 1)) := by
        simpa only [Nat.add_comm] using
          (isHomogeneous_esymm (n := n + 1) (r + 1)).mul (isHomogeneous_jackPolynomial delta hd top)
      have hright : (∑ s : top.StripIndex (r + 1), MvPolynomial.C (stripHookProduct delta top s.val) *
          jackPolynomial delta hd s.raised).IsHomogeneous (rowSum top.val + (r + 1)) := by
        apply MvPolynomial.IsHomogeneous.sum
        intro s _
        have h := (isHomogeneous_jackPolynomial delta hd s.raised).C_mul (stripHookProduct delta top s.val)
        simpa only [Signature.StripIndex.rowSum_raised] using h
      apply homogeneous_eq_of_lastOne hleft hright
      rw [map_mul, lastOneHom_esymm, lastOneHom_jackPolynomial, map_sum]
      simp only [map_mul, lastOneHom_C, lastOneHom_jackPolynomial]
      let f : Signature n → MvPolynomial (Fin n) ℝ := fun mu =>
        MvPolynomial.rename Fin.rev (jackPolynomial delta hd mu)
      let e1 := MvPolynomial.rename Fin.rev (MvPolynomial.esymm (Fin n) ℝ (r + 1))
      let e0 := MvPolynomial.rename Fin.rev (MvPolynomial.esymm (Fin n) ℝ r)
      have hcompat := strip_branching_test hd top r f
      simp only [MvPolynomial.smul_eq_C_mul] at hcompat
      have hih (m : ℕ) (row : LowerSignature top) :
          (∑ s : row.val.StripIndex m, MvPolynomial.C (stripHookProduct delta row.val s.val) * f s.raised) =
          MvPolynomial.rename Fin.rev (MvPolynomial.esymm (Fin n) ℝ m) * f row.val := by
        have h := congrArg (MvPolynomial.rename (Fin.rev : Fin n → Fin n)) (ih row.val m)
        simpa only [map_sum, map_mul, MvPolynomial.rename_C, f] using h.symm
      change (e1 + e0) *
          (∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) * f row.val) =
        ∑ s : top.StripIndex (r + 1), MvPolynomial.C (stripHookProduct delta top s.val) *
          ∑ row : LowerSignature s.raised, MvPolynomial.C (branchingProduct delta row.val.val s.raised.val) * f row.val
      rw [hcompat]
      simp_rw [hih]
      have hfactor (e : MvPolynomial (Fin n) ℝ) :
          (∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) * (e * f row.val)) =
          e * ∑ row : LowerSignature top, MvPolynomial.C (branchingProduct delta row.val.val top.val) * f row.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro row _
        ring
      rw [hfactor, hfactor]
      ring

/-- The same vertical-strip identity for the original complex branching evaluations. -/
theorem jackEvaluation_pieri_esymm {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n)
    (r : ℕ) (z : Fin n → ℂ) :
    (∑ a ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ a, z i) *
        jackEvaluation delta hd top z =
      ∑ s : top.StripIndex r, (stripHookProduct delta top s.val : ℂ) *
        jackEvaluation delta hd s.raised z := by
  have h := congrArg (MvPolynomial.eval₂ Complex.ofRealHom z) (jackPolynomial_pieri_esymm delta hd top r)
  have hcoe (a : ℝ) : Complex.ofRealHom a = (a : ℂ) := rfl
  simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_C,
    eval₂_jackPolynomial, MvPolynomial.esymm, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X, hcoe] using h

end CBetaE

end
