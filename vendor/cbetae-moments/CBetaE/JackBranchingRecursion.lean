/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FixedTopBranching

/-! # The exact finite-variable Jack branching recursion -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace FixedTopPattern

theorem extend_rowIncrement_castSucc {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (i : Fin n) :
    (a.extend top hi).toGTPattern.rowIncrement i.castSucc = a.toGTPattern.rowIncrement i := by
  unfold GTPattern.rowIncrement
  have h₁ := funext (a.extend_row top hi (i.val + 1) i.isLt)
  have h₀ := funext (a.extend_row top hi i.val (by omega))
  change rowSum ((a.extend top hi).row (i.val + 1) (by omega)) -
    rowSum ((a.extend top hi).row i.val (by omega)) = _
  rw [h₁, h₀]

theorem extend_rowIncrement_last {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (a.extend top hi).toGTPattern.rowIncrement (Fin.last n) = rowSum top.val - rowSum mu.val := by
  unfold GTPattern.rowIncrement
  change rowSum ((a.extend top hi).row (n + 1) le_rfl) -
    rowSum ((a.extend top hi).row n (by omega)) = _
  rw [(a.extend top hi).top_eq, funext (a.extend_row top hi n le_rfl), a.top_eq]

theorem extend_edgeWeight {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (delta : ℝ)
    (r : ℕ) (hr : r < n) :
    (a.extend top hi).toGTPattern.edgeWeight delta r (by omega) = a.toGTPattern.edgeWeight delta r hr := by
  unfold GTPattern.edgeWeight
  rw [funext (a.extend_row top hi r (by omega)), funext (a.extend_row top hi (r + 1) hr)]

/-- Splitting off the last edge preserves the literal finite-product weight. -/
theorem extend_weight {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (delta : ℝ) :
    (a.extend top hi).toGTPattern.weight delta =
      a.toGTPattern.weight delta * branchingProduct delta mu.val top.val := by
  unfold GTPattern.weight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  have hlast : (a.extend top hi).toGTPattern.edgeWeight delta n (by omega) =
      branchingProduct delta mu.val top.val := by
    unfold GTPattern.edgeWeight
    rw [(a.extend top hi).top_eq, funext (a.extend_row top hi n le_rfl), a.top_eq]
  rw [hlast]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  exact a.extend_edgeWeight top hi delta r.val r.isLt

end FixedTopPattern

/-- A single extended term factors into its lower term, last edge and last power. -/
theorem jackPolynomialTerm_extend {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (delta : ℝ) :
    jackPolynomialTerm (a.extend top hi).toGTPattern delta =
      MvPolynomial.C (branchingProduct delta mu.val top.val) *
        MvPolynomial.rename Fin.castSucc (jackPolynomialTerm a.toGTPattern delta) *
          MvPolynomial.X (Fin.last n) ^ (rowSum top.val - rowSum mu.val) := by
  unfold jackPolynomialTerm
  rw [a.extend_weight top hi delta, Fin.prod_univ_castSucc]
  simp only [map_mul, map_prod, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
    a.extend_rowIncrement_castSucc top hi, a.extend_rowIncrement_last top hi]
  ring

/-- Branching in the last variable, with exactly the source branching product. -/
theorem jackPolynomial_branching {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature (n + 1)) :
    jackPolynomial delta hd top =
      ∑ mu : LowerSignature top,
        MvPolynomial.C (branchingProduct delta mu.val.val top.val) *
          MvPolynomial.rename Fin.castSucc (jackPolynomial delta hd mu.val) *
            MvPolynomial.X (Fin.last n) ^ (rowSum top.val - rowSum mu.val.val) := by
  calc
    _ = ∑ b : (Σ mu : LowerSignature top, FixedTopPattern mu.val),
        jackPolynomialTerm (b.2.extend top b.1.property).toGTPattern delta := by
      unfold jackPolynomial
      apply Fintype.sum_equiv (fixedTopBranchingEquiv top)
      intro a
      exact congrArg (fun b : FixedTopPattern top => jackPolynomialTerm b.toGTPattern delta)
        ((fixedTopBranchingEquiv top).symm_apply_apply a).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro mu _
      simp_rw [jackPolynomialTerm_extend]
      rw [jackPolynomial, map_sum, Finset.mul_sum, Finset.sum_mul]

/-- The same recursion for the original complex evaluation. -/
theorem jackEvaluation_branching {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature (n + 1)) (z : Fin (n + 1) → ℂ) :
    jackEvaluation delta hd top z =
      ∑ mu : LowerSignature top,
        (branchingProduct delta mu.val.val top.val : ℂ) *
          jackEvaluation delta hd mu.val (fun i => z i.castSucc) *
            z (Fin.last n) ^ (rowSum top.val - rowSum mu.val.val) := by
  rw [← eval₂_jackPolynomial, jackPolynomial_branching]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename,
    eval₂_jackPolynomial, Function.comp_def]
  rfl

end CBetaE

end
