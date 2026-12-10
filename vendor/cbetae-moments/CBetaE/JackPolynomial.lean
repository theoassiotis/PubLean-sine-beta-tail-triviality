/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackEvaluation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The polynomial represented by the source Jack branching sum

Coefficients are real, exactly as in the source branching weights. Evaluation
into the complex numbers is proved to equal the existing `jackEvaluation`.
No symmetry or orthogonality property is assumed in this construction.
-/

@[expose] public section

open Finset

namespace CBetaE

namespace GTPattern

/-- Telescoping the actual natural-number increments through any initial rows. -/
theorem sum_rowIncrement_initial {h : ℕ} (a : GTPattern h) (r : ℕ) (hr : r ≤ h) :
    (∑ i : Fin r, a.rowIncrement ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) =
      rowSum (a.row r hr) := by
  induction r with
  | zero => simp only [Fin.sum_univ_zero, rowSum]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin r, a.rowIncrement ⟨i.val, by omega⟩) +
      (rowSum (a.row (r + 1) hr) - rowSum (a.row r (by omega))) = _
    rw [ih (by omega)]
    have hs := a.rowSum_le_succ r (by omega)
    omega

/-- The degree of each weighted monomial is the sum of the top row. -/
theorem sum_rowIncrement {h : ℕ} (a : GTPattern h) :
    (∑ i : Fin h, a.rowIncrement i) = rowSum (a.row h le_rfl) :=
  a.sum_rowIncrement_initial h le_rfl

end GTPattern

/-- The literal weighted monomial in Definition 2.1, before evaluation. -/
noncomputable def jackPolynomialTerm {n : ℕ} (a : GTPattern n) (delta : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (a.weight delta) * ∏ i, MvPolynomial.X i ^ a.rowIncrement i

/-- The finite branching polynomial with exactly the implemented source weights. -/
noncomputable def jackPolynomial {n : ℕ} (delta : ℝ) (_hd : 0 < delta)
    (top : Signature n) : MvPolynomial (Fin n) ℝ :=
  ∑ a : FixedTopPattern top, jackPolynomialTerm a.toGTPattern delta

/-- Evaluating one polynomial term recovers the original complex monomial. -/
theorem eval₂_jackPolynomialTerm {n : ℕ} (a : GTPattern n) (delta : ℝ) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (jackPolynomialTerm a delta) =
      jackMonomial a delta z := by
  simp only [jackPolynomialTerm, jackMonomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X]
  rfl

/-- Exact equality with the already implemented source definition, on its whole domain. -/
theorem eval₂_jackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (jackPolynomial delta hd top) =
      jackEvaluation delta hd top z := by
  simp only [jackPolynomial, jackEvaluation, MvPolynomial.eval₂_sum,
    eval₂_jackPolynomialTerm]

/-- Each polynomial term has the degree prescribed by its top row. -/
theorem isHomogeneous_jackPolynomialTerm {n : ℕ} (a : GTPattern n) (delta : ℝ) :
    (jackPolynomialTerm a delta).IsHomogeneous (rowSum (a.row n le_rfl)) := by
  unfold jackPolynomialTerm
  rw [← a.sum_rowIncrement]
  apply MvPolynomial.IsHomogeneous.C_mul
  exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _
    (fun i _ => MvPolynomial.isHomogeneous_X_pow i (a.rowIncrement i))

/-- Homogeneity follows from telescoping the row increments, without Jack theory. -/
theorem isHomogeneous_jackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) : (jackPolynomial delta hd top).IsHomogeneous (rowSum top.val) := by
  unfold jackPolynomial
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ _
  intro a _
  rw [← a.top_eq]
  exact isHomogeneous_jackPolynomialTerm a.toGTPattern delta

/-- The rectangular polynomial is a sum over the original rectangular arrays. -/
theorem jackPolynomial_rectangular {delta : ℝ} (hd : 0 < delta) (N m : ℕ) :
    jackPolynomial delta hd (rectangularSignature N m) =
      ∑ a : RectangularPattern N m, jackPolynomialTerm a.toGTPattern delta := by
  symm
  apply Fintype.sum_equiv (rectangularEquivFixedTop N m)
  intro a
  rfl

end CBetaE

end
