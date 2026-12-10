/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternWeights
public import Mathlib.Analysis.Complex.Basic

/-!
# Jack polynomial evaluation by the source's branching formula

This file implements Definition 2.1 for arbitrary non-negative signatures.
Symmetry, orthogonality and the CbetaE averaging identity are separate theorems;
they are not assumed in the definition.
-/

@[expose] public section

namespace CBetaE

namespace GTPattern

/-- Interlacing makes the row sums non-decreasing. -/
theorem rowSum_le_succ {h : ℕ} (a : GTPattern h) (r : ℕ) (hr : r < h) :
    rowSum (a.row r (by omega)) ≤ rowSum (a.row (r + 1) hr) := by
  have he : rowSum (a.row r (by omega)) ≤
      ∑ i : Fin r, a.row (r + 1) hr i.castSucc :=
    Finset.sum_le_sum fun i _ => (a.interlaces r hr i).2
  unfold rowSum
  rw [Fin.sum_univ_castSucc]
  exact he.trans (Nat.le_add_right _ _)

/-- The non-negative exponent attached to variable `r+1` in Definition 2.1. -/
def rowIncrement {h : ℕ} (a : GTPattern h) (r : Fin h) : ℕ :=
  rowSum (a.row (r.val + 1) r.isLt) - rowSum (a.row r.val (by omega))

/-- The exponent is the ordinary integer difference, without truncation. -/
theorem rowIncrement_int {h : ℕ} (a : GTPattern h) (r : Fin h) :
    (a.rowIncrement r : ℤ) =
      (rowSum (a.row (r.val + 1) r.isLt) : ℤ) - rowSum (a.row r.val (by omega)) :=
  Int.ofNat_sub (a.rowSum_le_succ r.val r.isLt)

end GTPattern

/-- All interlacing arrays with a specified non-negative top signature. -/
structure FixedTopPattern {n : ℕ} (top : Signature n) extends GTPattern n where
  top_eq : row n le_rfl = top.val

namespace FixedTopPattern

theorem entry_le_sum_top {n : ℕ} {top : Signature n} (a : FixedTopPattern top)
    (r c : ℕ) (hr : r ≤ n) (hc : c < r) : a.entry r c hr hc ≤ rowSum top.val := by
  have he := a.toGTPattern.entry_le_above r c (n - r) (by omega) hc
  have heq : a.entry (r + (n - r)) c (by omega) (by omega) = top.val ⟨c, by omega⟩ := by
    trans a.entry n c le_rfl (by omega)
    · apply a.toGTPattern.entry_congr <;> omega
    · exact congrFun a.top_eq _
  rw [heq] at he
  exact he.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (top.val i))
    (Finset.mem_univ (⟨c, by omega⟩ : Fin n)))

def boundedCoordinates {n : ℕ} {top : Signature n} (a : FixedTopPattern top) :
    (r : Fin (n + 1)) → Fin r.val → Fin (rowSum top.val + 1) :=
  fun r i => ⟨a.row r.val (by omega) i,
    Nat.lt_succ_of_le (a.entry_le_sum_top r.val i.val (by omega) i.isLt)⟩

theorem boundedCoordinates_injective {n : ℕ} (top : Signature n) :
    Function.Injective (boundedCoordinates (top := top)) := by
  intro a b hab
  have he : a.toGTPattern = b.toGTPattern := by
    apply GTPattern.ext
    intro r hr i
    exact congrArg Fin.val (congrFun (congrFun hab ⟨r, by omega⟩) i)
  cases a
  cases b
  cases he
  rfl

instance {n : ℕ} (top : Signature n) : Finite (FixedTopPattern top) :=
  Finite.of_injective boundedCoordinates (boundedCoordinates_injective top)

noncomputable instance {n : ℕ} (top : Signature n) : Fintype (FixedTopPattern top) :=
  Fintype.ofFinite _

end FixedTopPattern

/-- The rectangular signature `(N^m,0^m)` used in Proposition 2.3. -/
def rectangularSignature (N m : ℕ) : Signature (2 * m) :=
  ⟨fun i => if i.val < m then N else 0, by
    intro i j hij
    change (if j.val < m then N else 0) ≤ (if i.val < m then N else 0)
    split_ifs <;> omega⟩

/-- The rectangular implementation and the general fixed-top array space coincide. -/
def rectangularEquivFixedTop (N m : ℕ) :
    RectangularPattern N m ≃ FixedTopPattern (rectangularSignature N m) where
  toFun a := ⟨a.toGTPattern, funext a.top⟩
  invFun a := ⟨a.toGTPattern, fun i => congrFun a.top_eq i⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- A weighted monomial in the source's combinatorial formula. -/
noncomputable def jackMonomial {h : ℕ} (a : GTPattern h) (delta : ℝ)
    (z : Fin h → ℂ) : ℂ := (a.weight delta : ℂ) * ∏ r, z r ^ a.rowIncrement r

/-- Definition 2.1: literal finite branching-sum evaluation of the Jack polynomial. -/
noncomputable def jackEvaluation {n : ℕ} (delta : ℝ) (_hd : 0 < delta)
    (top : Signature n) (z : Fin n → ℂ) : ℂ :=
  ∑ a : FixedTopPattern top, jackMonomial a.toGTPattern delta z

/-- The rectangular Jack evaluation can be summed over the original rectangular patterns. -/
theorem jackEvaluation_rectangular {delta : ℝ} (hd : 0 < delta) (N m : ℕ)
    (z : Fin (2 * m) → ℂ) :
    jackEvaluation delta hd (rectangularSignature N m) z =
      ∑ a : RectangularPattern N m, jackMonomial a.toGTPattern delta z := by
  symm
  apply Fintype.sum_equiv (rectangularEquivFixedTop N m)
  intro a
  rfl

end CBetaE

end
