/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackPolynomialProperties

/-! # The unit top coefficient in the source branching polynomial

Only the prefix pattern can have the top-row exponent vector. Interlacing
bounds every row by the corresponding top prefix; equality of all prefix sums
forces equality entry by entry. This fixes the monic normalization directly.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The finitely supported exponent vector of a nonnegative signature. -/
noncomputable def signatureExponent {n : ℕ} (top : Signature n) : Fin n →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun i _ => top.val i)

@[simp] theorem signatureExponent_apply {n : ℕ} (top : Signature n) (i : Fin n) :
    signatureExponent top i = top.val i :=
  Finsupp.indicator_of_mem (Finset.mem_univ i) _

/-- Equality of the full increment vector forces the unique prefix pattern. -/
theorem eq_prefixFixedTopPattern_of_rowIncrement {n : ℕ} {top : Signature n}
    (a : FixedTopPattern top) (h : ∀ i, a.toGTPattern.rowIncrement i = top.val i) :
    a = prefixFixedTopPattern top := by
  have he : a.toGTPattern = (prefixFixedTopPattern top).toGTPattern := by
    apply GTPattern.ext
    intro r hr i
    have hs : (∑ j : Fin r, a.row r hr j) =
        ∑ j : Fin r, top.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ := by
      change rowSum (a.row r hr) = _
      rw [← a.toGTPattern.sum_rowIncrement_initial r hr]
      apply Finset.sum_congr rfl
      intro j _
      exact h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
    have hb : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        a.row r hr j ≤ top.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ :=
      fun j _ => a.entry_le_top r hr j
    exact (Finset.sum_eq_sum_iff_of_le hb).mp hs i (Finset.mem_univ i)
  cases a
  cases he
  rfl

/-- Every row-prefix sum of every source monomial is bounded by the top prefix. -/
theorem rowIncrement_prefix_le {n : ℕ} {top : Signature n} (a : FixedTopPattern top)
    (r : ℕ) (hr : r ≤ n) :
    (∑ j : Fin r, a.toGTPattern.rowIncrement ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) ≤
      ∑ j : Fin r, top.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ := by
  rw [a.toGTPattern.sum_rowIncrement_initial r hr]
  exact Finset.sum_le_sum fun j _ => a.entry_le_top r hr j

/-- A source monomial contributes to x^top exactly when it is the prefix pattern. -/
theorem coeff_jackPolynomialTerm_signature {n : ℕ} {top : Signature n}
    (a : FixedTopPattern top) {delta : ℝ} (hd : 0 < delta) :
    (jackPolynomialTerm a.toGTPattern delta).coeff (signatureExponent top) =
      if a = prefixFixedTopPattern top then 1 else 0 := by
  by_cases ha : a = prefixFixedTopPattern top
  · subst a
    rw [ite_eq_left rfl, jackPolynomialTerm_prefix top hd, MvPolynomial.coeff_prod_X_pow]
    exact ite_eq_left rfl
  · rw [ite_eq_right ha, jackPolynomialTerm, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_prod_X_pow]
    have hne : signatureExponent top ≠
        Finsupp.indicator Finset.univ (fun i _ => a.toGTPattern.rowIncrement i) := by
      intro he
      apply ha
      apply eq_prefixFixedTopPattern_of_rowIncrement a
      intro i
      have hi := congrArg (fun d : Fin n →₀ ℕ => d i) he
      simpa only [signatureExponent_apply, Finsupp.indicator_of_mem (Finset.mem_univ i)] using hi.symm
    rw [ite_eq_right hne, mul_zero]

/-- The top monomial has coefficient exactly one for every positive parameter. -/
theorem coeff_jackPolynomial_signature {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    (jackPolynomial delta hd top).coeff (signatureExponent top) = 1 := by
  rw [jackPolynomial, MvPolynomial.coeff_sum]
  simp only [coeff_jackPolynomialTerm_signature _ hd, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end CBetaE

end
