/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackPolynomialLeadingTerm
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Decomposing a fixed-top pattern at its penultimate row -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

namespace FixedTopPattern

@[ext] theorem ext {n : ℕ} {top : Signature n} {a b : FixedTopPattern top}
    (h : ∀ r hr i, a.row r hr i = b.row r hr i) : a = b := by
  have he : a.toGTPattern = b.toGTPattern := GTPattern.ext h
  cases a
  cases b
  cases he
  rfl

/-- Equality of rows also identifies fixed-top patterns across equal top indices. -/
theorem heq_of_rows {n : ℕ} {top₁ top₂ : Signature n}
    (a : FixedTopPattern top₁) (b : FixedTopPattern top₂)
    (h : ∀ r hr i, a.row r hr i = b.row r hr i) : HEq a b := by
  have ht : top₁ = top₂ := by
    apply Subtype.ext
    funext i
    exact (congrFun a.top_eq i).symm.trans ((h n le_rfl i).trans (congrFun b.top_eq i))
  subst top₂
  exact heq_of_eq (FixedTopPattern.ext h)

/-- The admissible penultimate signature. -/
def penultimate {n : ℕ} {top : Signature (n + 1)} (a : FixedTopPattern top) : Signature n :=
  ⟨a.row n (by omega), a.toGTPattern.antitone_row n (by omega)⟩

/-- Remove the top row, retaining every lower row and weight. -/
def truncate {n : ℕ} {top : Signature (n + 1)} (a : FixedTopPattern top) :
    FixedTopPattern a.penultimate where
  row r hr := a.row r (by omega)
  interlaces r hr := a.interlaces r (by omega)
  top_eq := rfl

/-- Attach a specified interlacing top row to a smaller fixed-top pattern. -/
def extend {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) : FixedTopPattern top where
  row r hr i := if h : r ≤ n then a.row r h i else top.val ⟨i.val, by omega⟩
  interlaces r hr i := by
    by_cases h : r < n
    · simpa only [dite_eq_left (by omega : r ≤ n), dite_eq_left (by omega : r + 1 ≤ n)] using a.interlaces r h i
    · have he : r = n := by omega
      subst r
      simp only [dite_eq_left le_rfl, dite_eq_right (by omega : ¬ n + 1 ≤ n)]
      simpa only [a.top_eq] using hi i
  top_eq := by
    funext i
    simp only [dite_eq_right (by omega : ¬ n + 1 ≤ n)]

@[simp] theorem extend_row {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) (r : ℕ) (hr : r ≤ n) (i : Fin r) :
    (a.extend top hi).row r (by omega) i = a.row r hr i := by
  simp only [extend, dite_eq_left hr]

@[simp] theorem extend_penultimate {n : ℕ} {mu : Signature n} (a : FixedTopPattern mu)
    (top : Signature (n + 1)) (hi : Interlaces mu.val top.val) :
    (a.extend top hi).penultimate = mu := by
  apply Subtype.ext
  funext i
  exact (extend_row a top hi n le_rfl i).trans (congrFun a.top_eq i)

end FixedTopPattern

/-- All and only the possible penultimate signatures under a given top. -/
def LowerSignature {n : ℕ} (top : Signature (n + 1)) :=
  {mu : Signature n // Interlaces mu.val top.val}

namespace LowerSignature

/-- The source branching exponent is a genuine nonnegative degree difference. -/
theorem rowSum_le_top {n : ℕ} {top : Signature (n + 1)} (mu : LowerSignature top) :
    rowSum mu.val.val ≤ rowSum top.val := by
  have h : rowSum mu.val.val ≤ ∑ i : Fin n, top.val i.castSucc :=
    Finset.sum_le_sum fun i _ => (mu.property i).2
  unfold rowSum
  rw [Fin.sum_univ_castSucc]
  exact h.trans (Nat.le_add_right _ _)

theorem degreeDifference_int {n : ℕ} {top : Signature (n + 1)} (mu : LowerSignature top) :
    ((rowSum top.val - rowSum mu.val.val : ℕ) : ℤ) =
      (rowSum top.val : ℤ) - (rowSum mu.val.val : ℤ) :=
  Int.ofNat_sub mu.rowSum_le_top

/-- Interlacing gives a finite bound on every coordinate. -/
def encode {n : ℕ} {top : Signature (n + 1)} (mu : LowerSignature top) :
    Fin n → Fin (rowSum top.val + 1) := fun i =>
  ⟨mu.val.val i, Nat.lt_succ_of_le ((mu.property i).2.trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (top.val j)) (Finset.mem_univ i.castSucc)))⟩

theorem encode_injective {n : ℕ} (top : Signature (n + 1)) :
    Function.Injective (encode (top := top)) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i)

instance {n : ℕ} (top : Signature (n + 1)) : Finite (LowerSignature top) :=
  Finite.of_injective encode (encode_injective top)

noncomputable instance {n : ℕ} (top : Signature (n + 1)) : Fintype (LowerSignature top) :=
  Fintype.ofFinite _

end LowerSignature

/-- Cutting at the penultimate row is an exact equivalence of finite pattern spaces. -/
def fixedTopBranchingEquiv {n : ℕ} (top : Signature (n + 1)) :
    FixedTopPattern top ≃ Σ mu : LowerSignature top, FixedTopPattern mu.val where
  toFun a := ⟨⟨a.penultimate, by simpa only [FixedTopPattern.penultimate, a.top_eq] using a.interlaces n (by omega)⟩, a.truncate⟩
  invFun b := b.2.extend top b.1.property
  left_inv a := by
    apply FixedTopPattern.ext
    intro r hr i
    by_cases h : r ≤ n
    · exact FixedTopPattern.extend_row _ _ _ r h i
    · have he : r = n + 1 := by omega
      subst r
      rw [FixedTopPattern.top_eq, a.top_eq]
  right_inv b := by
    rcases b with ⟨mu, a⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact a.extend_penultimate top mu.property
    · apply FixedTopPattern.heq_of_rows
      intro r hr i
      exact FixedTopPattern.extend_row a top mu.property r hr i

end CBetaE

end
