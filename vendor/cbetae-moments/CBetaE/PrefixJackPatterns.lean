/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackPolynomial

/-! # Prefix patterns and the full-height rectangular Jack polynomial -/

@[expose] public section

open Finset

namespace CBetaE

/-- The canonical pattern takes the first r entries of the top row at rank r. -/
def prefixFixedTopPattern {n : ℕ} (top : Signature n) : FixedTopPattern top where
  row r hr i := top.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
  interlaces r hr i := ⟨top.property (by exact Nat.le_succ i.val), le_rfl⟩
  top_eq := rfl

instance {n : ℕ} (top : Signature n) : Nonempty (FixedTopPattern top) :=
  ⟨prefixFixedTopPattern top⟩

/-- Each increment of the prefix pattern is the corresponding top-row entry. -/
theorem prefixFixedTopPattern_rowIncrement {n : ℕ} (top : Signature n) (i : Fin n) :
    (prefixFixedTopPattern top).toGTPattern.rowIncrement i = top.val i := by
  unfold GTPattern.rowIncrement rowSum
  rw [Fin.sum_univ_castSucc]
  change ((∑ j : Fin i.val, top.val ⟨j.val, by omega⟩) + top.val i) -
    (∑ j : Fin i.val, top.val ⟨j.val, by omega⟩) = top.val i
  omega

/-- All branching factors of the prefix pattern cancel exactly. -/
theorem prefixFixedTopPattern_weight {n : ℕ} (top : Signature n) {delta : ℝ} (hd : 0 < delta) :
    (prefixFixedTopPattern top).toGTPattern.weight delta = 1 := by
  unfold GTPattern.weight
  apply Finset.prod_eq_one
  intro r _
  unfold GTPattern.edgeWeight branchingProduct
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  split_ifs with hij
  · apply branchFactor_eq_one_of_top_eq hd
    exact top.property (show (⟨j.val, by omega⟩ : Fin n) ≥ ⟨i.val, by omega⟩ from hij)
  · rfl

/-- The prefix pattern supplies the source's top monomial with unit weight. -/
theorem jackPolynomialTerm_prefix {n : ℕ} (top : Signature n) {delta : ℝ} (hd : 0 < delta) :
    jackPolynomialTerm (prefixFixedTopPattern top).toGTPattern delta =
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ top.val i := by
  simp only [jackPolynomialTerm, prefixFixedTopPattern_weight top hd, map_one, one_mul,
    prefixFixedTopPattern_rowIncrement]

namespace FixedTopPattern

/-- Interlacing bounds every entry by the top entry in the same column. -/
theorem entry_le_top {n : ℕ} {top : Signature n} (a : FixedTopPattern top)
    (r : ℕ) (hr : r ≤ n) (i : Fin r) :
    a.row r hr i ≤ top.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ := by
  have h := a.toGTPattern.entry_le_above r i.val (n - r) (by omega) i.isLt
  have he : a.toGTPattern.entry (r + (n - r)) i.val (by omega) (by omega) =
      top.val ⟨i.val, by omega⟩ := by
    trans a.toGTPattern.entry n i.val le_rfl (by omega)
    · exact a.toGTPattern.entry_congr _ _ _ _ (by omega : r + (n - r) = n) rfl
    · exact congrFun a.top_eq _
  rw [he] at h
  exact h

/-- The opposite interlacing path supplies the other top-row bound. -/
theorem top_tail_le_entry {n : ℕ} {top : Signature n} (a : FixedTopPattern top)
    (r : ℕ) (hr : r ≤ n) (i : Fin r) :
    top.val ⟨i.val + (n - r), by omega⟩ ≤ a.row r hr i := by
  have h := a.toGTPattern.above_le_entry r i.val (n - r) (by omega) i.isLt
  have he : a.toGTPattern.entry (r + (n - r)) (i.val + (n - r)) (by omega) (by omega) =
      top.val ⟨i.val + (n - r), by omega⟩ := by
    trans a.toGTPattern.entry n (i.val + (n - r)) le_rfl (by omega)
    · exact a.toGTPattern.entry_congr _ _ _ _ (by omega : r + (n - r) = n) rfl
    · exact congrFun a.top_eq _
  rw [he] at h
  exact h

end FixedTopPattern

/-- The full-height rectangle `(L,...,L)` in n variables. -/
def constantSignature (n L : ℕ) : Signature n := ⟨fun _ => L, fun _ _ _ => le_rfl⟩

/-- Every entry below a full-height rectangular top row is forced. -/
theorem row_eq_of_constant_top {n L : ℕ} (a : FixedTopPattern (constantSignature n L))
    (r : ℕ) (hr : r ≤ n) (i : Fin r) : a.row r hr i = L := by
  exact le_antisymm (a.entry_le_top r hr i) (a.top_tail_le_entry r hr i)

instance (n L : ℕ) : Subsingleton (FixedTopPattern (constantSignature n L)) where
  allEq a b := by
    have h : a.toGTPattern = b.toGTPattern := by
      apply GTPattern.ext
      intro r hr i
      rw [row_eq_of_constant_top a r hr i, row_eq_of_constant_top b r hr i]
    cases a
    cases b
    cases h
    rfl

/-- The rectangular polynomial needed by the later circular projection argument. -/
theorem jackPolynomial_constantSignature {delta : ℝ} (hd : 0 < delta) (n L : ℕ) :
    jackPolynomial delta hd (constantSignature n L) =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) ^ L := by
  unfold jackPolynomial
  rw [Fintype.sum_subsingleton _ (prefixFixedTopPattern (constantSignature n L)),
    jackPolynomialTerm_prefix _ hd]
  change (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ L) = _
  rw [Finset.prod_pow]

/-- Evaluation of a full-height rectangle is the corresponding determinant power. -/
theorem jackEvaluation_constantSignature {delta : ℝ} (hd : 0 < delta) (n L : ℕ) (z : Fin n → ℂ) :
    jackEvaluation delta hd (constantSignature n L) z = (∏ i, z i) ^ L := by
  rw [← eval₂_jackPolynomial, jackPolynomial_constantSignature hd]
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]

end CBetaE

end
