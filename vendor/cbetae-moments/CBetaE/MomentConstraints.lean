/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.RowSums

/-!
# The constrained array spaces in Lemma 2.6

`JPattern` and `IPattern` are the source's `J_N(k;q)` and `I_N(k;q)`.
The condition `2 * j ≤ k` expresses `j ≤ floor(k / 2)` without division.
The two middle-row conditions in the even case are the same condition.
-/

@[expose] public section

namespace CBetaE

/-- The row-sum constraints on the full triangle. -/
def JConstraints {N k q : ℕ} (a : RectangularPattern N (k * q)) : Prop :=
  ∀ j : ℕ, 0 < j → (hjk : j < k) →
    rowSum (a.row (2 * (j * q)) (by
      have := Nat.mul_le_mul_right q (Nat.le_of_lt hjk)
      omega)) = N * (j * q)

/-- The row-sum constraints on both halves of the paired array. -/
def IConstraints {N k q : ℕ} (a : PairedPattern N (k * q)) : Prop :=
  ∀ j : ℕ, 0 < j → (hjk : 2 * j ≤ k) →
    rowSum (a.left.row (2 * (j * q)) (by
      have := Nat.mul_le_mul_right q hjk
      simpa only [Nat.mul_assoc] using this)) = N * (j * q) ∧
    rowSum (a.right.row (2 * (j * q)) (by
      have := Nat.mul_le_mul_right q hjk
      simpa only [Nat.mul_assoc] using this)) = N * (j * q)

/-- The source's full constrained rectangular GT patterns. -/
def JPattern (N k q : ℕ) := {a : RectangularPattern N (k * q) // JConstraints a}

/-- The source's constrained paired interlacing arrays. -/
def IPattern (N k q : ℕ) := {a : PairedPattern N (k * q) // IConstraints a}

namespace PairedPattern

/-- Reflecting a cut above the middle gives a cut below the middle. -/
private theorem reflected_cut (k q j : ℕ) :
    (k - j) * q = k * q - j * q := Nat.sub_mul k j q

/-- All source sum constraints are preserved in both directions. -/
theorem constraints_iff {N k q : ℕ} (a : PairedPattern N (k * q)) :
    JConstraints a.toRectangular ↔ IConstraints a := by
  constructor
  · intro h j hj hjk
    have hjlt : j < k := by omega
    have hrow : 2 * (j * q) ≤ k * q := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q hjk
    constructor
    · simpa only [a.rowSum_restored_lower _ hrow] using h j hj hjlt
    · have hj' : 0 < k - j := by omega
      have hjk' : k - j < k := by omega
      have hmul : j * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
      have href := reflected_cut k q j
      have hbig : k * q ≤ 2 * ((k - j) * q) := by omega
      have htop : 2 * ((k - j) * q) ≤ 2 * (k * q) := by omega
      have hc := h (k - j) hj' hjk'
      rw [a.rowSum_restored_high _ htop hbig] at hc
      have hdim : 2 * (k * q) - 2 * ((k - j) * q) = 2 * (j * q) := by omega
      have hadd : (2 * ((k - j) * q) - k * q) + j * q = (k - j) * q := by omega
      have htarget : N * (2 * ((k - j) * q) - k * q) + N * (j * q) =
          N * ((k - j) * q) := by rw [← Nat.mul_add, hadd]
      exact (a.right.rowSum_congr (by omega) (by omega) hdim).symm.trans
        (Nat.add_left_cancel (hc.trans htarget.symm))
  · intro h j hj hjk
    have hmul : j * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
    by_cases hlow : 2 * j ≤ k
    · have hrow : 2 * (j * q) ≤ k * q := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q hlow
      rw [a.rowSum_restored_lower _ hrow]
      exact (h j hj hlow).1
    · have hj' : 0 < k - j := by omega
      have hjk' : 2 * (k - j) ≤ k := by omega
      have hc := (h (k - j) hj' hjk').2
      have href := reflected_cut k q j
      have hrow : k * q ≤ 2 * (j * q) := by
        have := Nat.mul_le_mul_right q (by omega : k ≤ 2 * j)
        simpa only [Nat.mul_assoc] using this
      rw [a.rowSum_restored_high _ (by omega) hrow]
      have hdim : 2 * (k * q) - 2 * (j * q) = 2 * ((k - j) * q) := by omega
      rw [a.right.rowSum_congr (by omega) (by omega) hdim, hc]
      have hadd : (2 * (j * q) - k * q) + (k - j) * q = j * q := by omega
      rw [← Nat.mul_add, hadd]

end PairedPattern

/-- The source's floor notation and the division-free constraint index range coincide. -/
theorem selected_row_iff (j k : ℕ) : j ≤ k / 2 ↔ 2 * j ≤ k := by omega

end CBetaE

end
