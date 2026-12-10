/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousCoordinates

/-! # The exact number of independent continuous coordinates -/

@[expose] public section

namespace CBetaE.Continuous

/-- The pivot on the `j+1`-st source constraint diagonal. -/
def pivotPosition {k q : ℕ} (hq : 0 < q) (j : Fin (k - 1)) : SquareIndex (k * q) :=
  have hj : j.val + 1 < k := by omega
  have hm : (j.val + 1) * q < k * q := Nat.mul_lt_mul_of_pos_right hj hq
  have hp : 0 < (j.val + 1) * q := Nat.mul_pos (by omega) hq
  if h : 2 * ((j.val + 1) * q) ≤ k * q then
    (⟨0, by omega⟩, ⟨2 * ((j.val + 1) * q) - 1, by omega⟩)
  else
    (⟨2 * ((j.val + 1) * q) - k * q, by omega⟩, ⟨k * q - 1, by omega⟩)

theorem pivotPosition_diagonal {k q : ℕ} (hq : 0 < q) (j : Fin (k - 1)) :
    diagonalNumber (pivotPosition hq j) + 1 = 2 * ((j.val + 1) * q) := by
  have hm := Nat.mul_lt_mul_of_pos_right (by omega : j.val + 1 < k) hq
  have hp : 0 < (j.val + 1) * q := Nat.mul_pos (by omega) hq
  unfold pivotPosition diagonalNumber
  split_ifs <;> simp only <;> omega

theorem isPivot_pivotPosition {k q : ℕ} (hq : 0 < q) (j : Fin (k - 1)) :
    IsPivot k q (pivotPosition hq j) := by
  constructor
  · unfold pivotPosition
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (by simp only; have := j.isLt; have := Nat.mul_pos (by omega : 0 < k) hq; omega)
  · exact ⟨j, pivotPosition_diagonal hq j⟩

/-- Pivot coordinates correspond exactly to the `k-1` independent constraints. -/
noncomputable def pivotEquiv {k q : ℕ} (hq : 0 < q) :
    Fin (k - 1) ≃ {p : SquareIndex (k * q) // IsPivot k q p} :=
  Equiv.ofBijective (fun j => ⟨pivotPosition hq j, isPivot_pivotPosition hq j⟩) (by
    constructor
    · intro i j hij
      have hd := congrArg (fun p => diagonalNumber p.val) hij
      change diagonalNumber (pivotPosition hq i) = diagonalNumber (pivotPosition hq j) at hd
      have hi := pivotPosition_diagonal hq i
      have hj := pivotPosition_diagonal hq j
      have he : (i.val + 1) * q = (j.val + 1) * q := by omega
      apply Fin.ext
      nlinarith
    · intro p
      obtain ⟨j, hj⟩ := p.property.2
      refine ⟨j, Subtype.ext ?_⟩
      apply pivot_unique_on_diagonal p.property (isPivot_pivotPosition hq j)
      have hd := pivotPosition_diagonal hq j
      omega)

/-- The dimension in equation (15) is precisely `(k*q)^2-(k-1)`. -/
theorem card_freeIndex {k q : ℕ} (hq : 0 < q) :
    Fintype.card (FreeIndex k q) = (k * q) ^ 2 - (k - 1) := by
  have hp : Fintype.card {p : SquareIndex (k * q) // IsPivot k q p} = k - 1 := by
    rw [← Fintype.card_congr (pivotEquiv hq), Fintype.card_fin]
  change Fintype.card {p : SquareIndex (k * q) // ¬IsPivot k q p} = _
  rw [Fintype.card_subtype_compl, hp]
  simp only [SquareIndex, Fintype.card_prod, Fintype.card_fin, pow_two]

end CBetaE.Continuous

end
