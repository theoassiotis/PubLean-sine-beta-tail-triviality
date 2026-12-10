/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackBranchingRecursion

/-! # The exact two-step branching sum preceding general symmetry

This expansion isolates the finite weighted sum that a general adjacent-swap
proof must compare. No commutation or symmetry premise is assumed.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The complete finite set of two successive lower rows under a top signature. -/
abbrev TwoStepLower {n : ℕ} (top : Signature (n + 2)) :=
  Σ mu : LowerSignature top, LowerSignature mu.val

/-- The exact two-variable branching polynomial with a specified bottom row. -/
noncomputable def twoStepBranchingKernel {n : ℕ} (delta : ℝ) (top : Signature (n + 2))
    (bottom : Signature n) : MvPolynomial (Fin 2) ℝ :=
  ∑ b : TwoStepLower top,
    if b.2.val = bottom then
      MvPolynomial.C (branchingProduct delta b.1.val.val top.val *
        branchingProduct delta b.2.val.val b.1.val.val) *
          MvPolynomial.X 0 ^ (rowSum b.1.val.val - rowSum bottom.val) *
            MvPolynomial.X 1 ^ (rowSum top.val - rowSum b.1.val.val)
    else 0

/-- Expanding the actual source polynomial at its last two variables. -/
theorem jackPolynomial_twoStepBranching {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature (n + 2)) :
    jackPolynomial delta hd top =
      ∑ b : TwoStepLower top,
        MvPolynomial.C (branchingProduct delta b.1.val.val top.val *
          branchingProduct delta b.2.val.val b.1.val.val) *
            MvPolynomial.rename (fun i : Fin n => i.castSucc.castSucc)
              (jackPolynomial delta hd b.2.val) *
            MvPolynomial.X (Fin.last n).castSucc ^ (rowSum b.1.val.val - rowSum b.2.val.val) *
            MvPolynomial.X (Fin.last (n + 1)) ^ (rowSum top.val - rowSum b.1.val.val) := by
  rw [jackPolynomial_branching, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro mu _
  rw [jackPolynomial_branching, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro nu _
  simp only [map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
    MvPolynomial.rename_rename, Function.comp_def]
  ring

end CBetaE

end
