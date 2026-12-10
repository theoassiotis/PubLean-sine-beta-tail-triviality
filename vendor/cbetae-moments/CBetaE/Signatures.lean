/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Fin.Basic

/-!
# Non-negative signatures and interlacing arrays

The conventions are those of arXiv:2011.10323v3, Section 2. Rows are indexed by
their lengths; entries use zero-based `Fin` indices. The length-zero row is empty.
-/

@[expose] public section

namespace CBetaE

/-- A non-negative signature, in decreasing order. -/
def Signature (n : ℕ) := {lam : Fin n → ℕ // Antitone lam}

/-- The two inequalities at each position of two interlacing rows. -/
def Interlaces {n : ℕ} (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) : Prop :=
  ∀ i : Fin n, lam i.succ ≤ mu i ∧ mu i ≤ lam i.castSucc

/-- The sum of the entries of a row. -/
def rowSum {n : ℕ} (lam : Fin n → ℕ) : ℕ := ∑ i, lam i

/-- Row data for a triangular array of height `h`, including its empty row. -/
abbrev Triangle (h : ℕ) := ∀ r : ℕ, r ≤ h → Fin r → ℕ

/-- A Gelfand--Tsetlin array with non-negative entries. -/
structure GTPattern (h : ℕ) where
  row : Triangle h
  interlaces : ∀ r (hr : r < h), Interlaces (row r (by omega)) (row (r + 1) hr)

namespace GTPattern

/-- An entry of a pattern, with natural-number row and column indices. -/
def entry {h : ℕ} (a : GTPattern h) (r c : ℕ) (hr : r ≤ h) (hc : c < r) : ℕ :=
  a.row r hr ⟨c, hc⟩

@[ext]
theorem ext {h : ℕ} {a b : GTPattern h}
    (he : ∀ r hr i, a.row r hr i = b.row r hr i) : a = b := by
  cases a with
  | mk ar ai =>
    cases b with
    | mk br bi =>
      have hrow : ar = br := funext fun r => funext fun hr => funext (he r hr)
      cases hrow
      rfl

theorem entry_congr {h : ℕ} (a : GTPattern h) {r s c d : ℕ}
    (hr : r ≤ h) (hs : s ≤ h) (hc : c < r) (hd : d < s)
    (hrs : r = s) (hcd : c = d) : a.entry r c hr hc = a.entry s d hs hd := by
  subst s
  subst d
  rfl

theorem rowSum_congr {h : ℕ} (a : GTPattern h) {r s : ℕ}
    (hr : r ≤ h) (hs : s ≤ h) (he : r = s) :
    rowSum (a.row r hr) = rowSum (a.row s hs) := by
  subst s
  rfl

theorem interlaces_entry {h : ℕ} (a : GTPattern h) {r c : ℕ}
    (hr : r < h) (hc : c < r) :
    a.entry (r + 1) (c + 1) hr (by omega) ≤ a.entry r c (by omega) hc ∧
    a.entry r c (by omega) hc ≤ a.entry (r + 1) c hr (by omega) :=
  a.interlaces r hr ⟨c, hc⟩

/-- Moving upwards in a fixed column increases the entry. -/
theorem entry_le_above {h : ℕ} (a : GTPattern h) (r c d : ℕ)
    (hrd : r + d ≤ h) (hc : c < r) :
    a.entry r c (by omega) hc ≤ a.entry (r + d) c hrd (by omega) := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    exact (ih (by omega)).trans
      (a.interlaces_entry (r := r + d) (c := c) (by omega) (by omega)).2

/-- Moving upwards and to the right decreases the entry. -/
theorem above_le_entry {h : ℕ} (a : GTPattern h) (r c d : ℕ)
    (hrd : r + d ≤ h) (hc : c < r) :
    a.entry (r + d) (c + d) hrd (by omega) ≤ a.entry r c (by omega) hc := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    exact (a.interlaces_entry (r := r + d) (c := c + d) (by omega) (by omega)).1.trans
      (ih (by omega))

/-- Every row is a signature: the interlacing inequalities imply decreasing order. -/
theorem antitone_row {h : ℕ} (a : GTPattern h) (r : ℕ) (hr : r ≤ h) :
    Antitone (a.row r hr) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact (a.interlaces r (by omega) i).1.trans (a.interlaces r (by omega) i).2

end GTPattern

end CBetaE

end
