/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayCoordinateSplit
public import CBetaE.ContinuousRowSums

/-! # The single eliminated middle-row variable for k=2 -/

@[expose] public section

namespace CBetaE.Continuous

abbrev TwoSplitArrayIndex (q : ℕ) := Fin (2 * q - 1) ⊕
  (LowerArrayIndex (2 * q) ⊕ LowerArrayIndex (2 * q))

def twoSplitInclude {q : ℕ} (hq : 0 < q) : TwoSplitArrayIndex q → SplitArrayIndex (2 * q)
  | .inl i => .inl ⟨i.val + 1, by omega⟩
  | .inr i => .inr i

def twoSplitPosition {q : ℕ} (hq : 0 < q) (i : TwoSplitArrayIndex q) : FreeIndex 2 q :=
  ⟨splitArrayPosition (twoSplitInclude hq i), by
    rw [isPivot_two_iff]
    rcases i with i | (⟨r, i⟩ | ⟨r, i⟩) <;> dsimp [twoSplitInclude, splitArrayPosition]
    · omega
    · have := r.isLt; have := i.isLt; omega
    · have := r.isLt; have := i.isLt; omega⟩

theorem twoSplitPosition_bijective {q : ℕ} (hq : 0 < q) :
    Function.Bijective (twoSplitPosition hq) := by
  constructor
  · intro a b hab
    have hs := splitArrayPosition_injective (2 * q) (congrArg Subtype.val hab)
    rcases a with a | a <;> rcases b with b | b
    · apply congrArg Sum.inl
      apply Fin.ext
      have h := congrArg (fun x : SplitArrayIndex (2 * q) =>
        match x with | .inl i => i.val | .inr _ => 0) hs
      dsimp [twoSplitInclude] at h
      omega
    · cases hs
    · cases hs
    · exact congrArg Sum.inr (Sum.inr.inj hs)
  · intro p
    obtain ⟨s, hs⟩ := splitArrayPosition_surjective (2 * q) p.val
    rcases s with i | i
    · have hi : 0 < i.val := by
        by_contra h
        have hi0 : i.val = 0 := by omega
        apply p.property
        rw [isPivot_two_iff, ← hs]
        dsimp [splitArrayPosition]
        constructor <;> omega
      refine ⟨.inl ⟨i.val - 1, by omega⟩, ?_⟩
      apply Subtype.ext
      convert hs using 1
      change splitArrayPosition (twoSplitInclude hq (.inl ⟨i.val - 1, by omega⟩)) = splitArrayPosition (.inl i)
      apply congrArg splitArrayPosition
      apply congrArg Sum.inl
      apply Fin.ext
      dsimp [twoSplitInclude]
      omega
    · exact ⟨.inr i, Subtype.ext hs⟩

noncomputable def twoFreeIndexEquiv {q : ℕ} (hq : 0 < q) :
    TwoSplitArrayIndex q ≃ FreeIndex 2 q :=
  Equiv.ofBijective (twoSplitPosition hq) (twoSplitPosition_bijective hq)

theorem sum_fin_pred {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, hn⟩ + ∑ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_succ]
  apply congrArg₂ (· + ·)
  · apply congrArg f
    apply Fin.ext
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rfl

/-- The discarded entry is recovered with coefficient one. -/
theorem restore_two_middle_first {q : ℕ} (hq : 0 < q) (x : FreeIndex 2 q → ℝ) :
    leftRow (restore x) (2 * q) le_rfl ⟨0, by omega⟩ = (q : ℝ) -
      ∑ i : Fin (2 * q - 1), leftRow (restore x) (2 * q) le_rfl ⟨i.val + 1, by omega⟩ := by
  let p : SquareIndex (2 * q) := (⟨0, by omega⟩, Fin.last (2 * q - 1) |>.cast (by omega))
  have hp : IsPivot 2 q p := by
    rw [isPivot_two_iff]
    dsimp [p]
    constructor <;> omega
  have hd : diagonalNumber p + 1 = 2 * q := by dsimp [diagonalNumber, p]; omega
  have hs : diagonalSize p = 2 * q := by
    unfold diagonalSize
    split_ifs <;> omega
  have h : (∑ i : Fin (2 * q), leftRow (restore x) (2 * q) le_rfl i) = (q : ℝ) := by
    rw [sum_leftRow _ le_rfl p hd, restore_diagonal_sum x p hp, hs]
    push_cast
    ring
  rw [sum_fin_pred (by omega : 0 < 2 * q)] at h
  linarith

end CBetaE.Continuous

end
