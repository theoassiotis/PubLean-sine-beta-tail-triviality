/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousPatterns

/-! # Splitting the square chart at its shared middle row

The coordinate permutation separates the middle row and the two strict lower
triangles. It is independent of beta and does not change Lebesgue measure.
-/

@[expose] public section

namespace CBetaE.Continuous

abbrev LowerArrayIndex (m : ℕ) := Σ r : Fin m, Fin r.val

abbrev SplitArrayIndex (m : ℕ) := Fin m ⊕ (LowerArrayIndex m ⊕ LowerArrayIndex m)

/-- The actual square position of a middle, left or right coordinate. -/
def splitArrayPosition {m : ℕ} : SplitArrayIndex m → SquareIndex m
  | .inl i => (i, ⟨m - 1 - i.val, by omega⟩)
  | .inr (.inl ⟨r, i⟩) => (⟨i.val, by omega⟩, ⟨r.val - 1 - i.val, by omega⟩)
  | .inr (.inr ⟨r, i⟩) => (⟨m - r.val + i.val, by omega⟩, ⟨m - 1 - i.val, by omega⟩)

theorem splitArrayPosition_injective (m : ℕ) :
    Function.Injective (splitArrayPosition (m := m)) := by
  intro a b hab
  have h₁ := congrArg (fun p : SquareIndex m => p.1.val) hab
  have h₂ := congrArg (fun p : SquareIndex m => p.2.val) hab
  rcases a with i | (⟨r, i⟩ | ⟨r, i⟩) <;>
    rcases b with j | (⟨s, j⟩ | ⟨s, j⟩) <;>
    simp only [splitArrayPosition] at h₁ h₂
  · exact congrArg Sum.inl (Fin.ext h₁)
  · have := s.isLt; have := j.isLt; have := i.isLt; omega
  · have := s.isLt; have := j.isLt; have := i.isLt; omega
  · have := r.isLt; have := i.isLt; have := j.isLt; omega
  · have hrs : r = s := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst s
    have hij : i = j := Fin.ext h₁
    subst j
    rfl
  · have := r.isLt; have := s.isLt; have := i.isLt; have := j.isLt; omega
  · have := r.isLt; have := i.isLt; have := j.isLt; omega
  · have := r.isLt; have := s.isLt; have := i.isLt; have := j.isLt; omega
  · have hij : i.val = j.val := by have := i.isLt; have := j.isLt; have := r.isLt; have := s.isLt; omega
    have hrs : r = s := Fin.ext (by omega)
    subst s
    have he : i = j := Fin.ext hij
    subst j
    rfl

theorem splitArrayPosition_surjective (m : ℕ) :
    Function.Surjective (splitArrayPosition (m := m)) := by
  intro p
  have hp₁ := p.1.isLt
  have hp₂ := p.2.isLt
  by_cases h : p.1.val + p.2.val < m - 1
  · refine ⟨.inr (.inl ⟨⟨p.1.val + p.2.val + 1, by omega⟩,
      ⟨p.1.val, by dsimp; omega⟩⟩), ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [splitArrayPosition]
    all_goals omega
  · by_cases he : p.1.val + p.2.val = m - 1
    · refine ⟨.inl p.1, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp [splitArrayPosition]
      all_goals omega
    · refine ⟨.inr (.inr ⟨⟨2 * m - 1 - (p.1.val + p.2.val), by omega⟩,
        ⟨m - 1 - p.2.val, by dsimp; omega⟩⟩), ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp [splitArrayPosition] <;> omega

/-- Coordinate permutation, with the position map as its forward direction. -/
noncomputable def splitArrayIndexEquiv (m : ℕ) : SplitArrayIndex m ≃ SquareIndex m :=
  Equiv.ofBijective splitArrayPosition ⟨splitArrayPosition_injective m, splitArrayPosition_surjective m⟩

@[simp] theorem splitArrayIndexEquiv_apply {m : ℕ} (i : SplitArrayIndex m) :
    splitArrayIndexEquiv m i = splitArrayPosition i := rfl

/-- There is no deleted coordinate when k=1. -/
theorem not_isPivot_one {q : ℕ} (p : SquareIndex (1 * q)) : ¬ IsPivot 1 q p := by
  rintro ⟨_, j, _⟩
  exact Fin.elim0 j

noncomputable def oneFreeIndexEquiv (q : ℕ) : FreeIndex 1 q ≃ SquareIndex q where
  toFun p := ⟨⟨p.val.1.val, by simpa using p.val.1.isLt⟩,
    ⟨p.val.2.val, by simpa using p.val.2.isLt⟩⟩
  invFun p := ⟨⟨⟨p.1.val, by simpa only [Nat.one_mul] using p.1.isLt⟩,
    ⟨p.2.val, by simpa only [Nat.one_mul] using p.2.isLt⟩⟩, not_isPivot_one _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For k=2 the sole pivot is the first middle-row coordinate. -/
theorem isPivot_two_iff {q : ℕ} (p : SquareIndex (2 * q)) :
    IsPivot 2 q p ↔ p.1.val = 0 ∧ p.2.val + 1 = 2 * q := by
  constructor
  · rintro ⟨h, j, hj⟩
    have hj0 : j.val = 0 := by have := j.isLt; omega
    simp only [diagonalNumber, hj0, zero_add, one_mul] at hj
    rcases h with h | h <;> constructor <;> omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨Or.inl h₁, ⟨0, by simp [diagonalNumber, h₁, h₂]⟩⟩

end CBetaE.Continuous

end
