/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PrefixJackPatterns

/-! # Positivity, exact degree and scaling of the branching Jack polynomial -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Every coefficient of a branching term is nonnegative for positive parameter. -/
theorem coeff_jackPolynomialTerm_nonneg {n : ℕ} (a : GTPattern n) {delta : ℝ}
    (hd : 0 < delta) (d : Fin n →₀ ℕ) : 0 ≤ (jackPolynomialTerm a delta).coeff d := by
  rw [jackPolynomialTerm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  split_ifs
  · simpa only [mul_one] using (a.weight_pos hd).le
  · simp only [mul_zero, le_refl]

/-- The source polynomial has nonnegative real coefficients. -/
theorem coeff_jackPolynomial_nonneg {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (d : Fin n →₀ ℕ) : 0 ≤ (jackPolynomial delta hd top).coeff d := by
  rw [jackPolynomial, MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun a _ => coeff_jackPolynomialTerm_nonneg a.toGTPattern hd d

/-- Real evaluation is the literal finite sum of positive weighted monomials. -/
theorem eval_jackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (x : Fin n → ℝ) :
    MvPolynomial.eval x (jackPolynomial delta hd top) =
      ∑ a : FixedTopPattern top, a.toGTPattern.weight delta *
        ∏ i, x i ^ a.toGTPattern.rowIncrement i := by
  simp only [jackPolynomial, jackPolynomialTerm, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
    MvPolynomial.eval_pow, MvPolynomial.eval_X]

/-- The polynomial is strictly positive on the positive orthant, including rank zero. -/
theorem eval_jackPolynomial_pos {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x (jackPolynomial delta hd top) := by
  rw [eval_jackPolynomial]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro a _
  exact mul_pos (a.toGTPattern.weight_pos hd)
    (Finset.prod_pos fun i _ => pow_pos (hx i) _)

/-- In particular no branching Jack polynomial vanishes identically. -/
theorem jackPolynomial_ne_zero {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    jackPolynomial delta hd top ≠ 0 := by
  intro he
  have hpos := eval_jackPolynomial_pos delta hd top (fun _ => 1) (fun _ => zero_lt_one)
  rw [he, map_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- The homogeneous degree is exact, rather than merely an upper bound. -/
theorem totalDegree_jackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    (jackPolynomial delta hd top).totalDegree = rowSum top.val :=
  (isHomogeneous_jackPolynomial delta hd top).totalDegree (jackPolynomial_ne_zero delta hd top)

/-- Scaling every variable scales each source monomial by its top-row degree. -/
theorem jackMonomial_scale {n : ℕ} (a : GTPattern n) (delta : ℝ) (c : ℂ) (z : Fin n → ℂ) :
    jackMonomial a delta (fun i => c * z i) =
      c ^ rowSum (a.row n le_rfl) * jackMonomial a delta z := by
  simp only [jackMonomial, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, a.sum_rowIncrement]
  ring

/-- Complex scaling, also at c=0; later sign cancellation uses c=-1. -/
theorem jackEvaluation_scale {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (c : ℂ) (z : Fin n → ℂ) :
    jackEvaluation delta hd top (fun i => c * z i) =
      c ^ rowSum top.val * jackEvaluation delta hd top z := by
  unfold jackEvaluation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [jackMonomial_scale, a.top_eq]

/-- The degree of the exact padded rectangle used by the moment formula. -/
theorem rowSum_rectangularSignature (N m : ℕ) : rowSum (rectangularSignature N m).val = N * m := by
  change (∑ i : Fin (2 * m), if i.val < m then N else 0) = N * m
  rw [show 2 * m = m + m by omega, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.isLt, ite_true, Fin.val_natAdd]
  have hzero : (∑ i : Fin m, if m + i.val < m then N else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (by omega)]
  rw [hzero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Sign cancellation for precisely the source rectangular evaluation. -/
theorem jackEvaluation_rectangular_neg {delta : ℝ} (hd : 0 < delta) (N m : ℕ)
    (z : Fin (2 * m) → ℂ) :
    jackEvaluation delta hd (rectangularSignature N m) (fun i => -z i) =
      (-1 : ℂ) ^ (N * m) * jackEvaluation delta hd (rectangularSignature N m) z := by
  simpa only [neg_one_mul, rowSum_rectangularSignature] using
    jackEvaluation_scale delta hd (rectangularSignature N m) (-1) z

end CBetaE

end
