/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternCorrespondence
public import CBetaE.WeightPadding

/-!
# The weight identity in Lemma 2.7

All padding hypotheses are proved from the original rectangular pattern.
The theorem holds for every positive Jack parameter, hence for `2 / beta`.
-/

@[expose] public section

namespace CBetaE

/-- The source's `e_N`: append a zero and prepend `N`, including on an empty row. -/
def edgeExtension {n : ℕ} (N : ℕ) (row : Fin n → ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons N (Fin.snoc row 0)

/-- The endpoint extension reverses an interlacing pair, as stated before Lemma 2.7. -/
theorem interlaces_edgeExtension {n N : ℕ} {mu : Fin n → ℕ} {nu : Fin (n + 1) → ℕ}
    (hi : Interlaces mu nu) (hnu : ∀ i, nu i ≤ N) : Interlaces nu (edgeExtension N mu) := by
  intro i
  constructor
  · change (Fin.snoc mu 0 : Fin (n + 1) → ℕ) i ≤ nu i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact Nat.zero_le _
    · rw [Fin.snoc_castSucc]
      exact (hi j).2
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [edgeExtension, Fin.castSucc_zero, Fin.cons_zero] using hnu 0
    · simpa only [edgeExtension, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
        using (hi j).1

namespace RectangularPattern

theorem lowerRow_padding {N m : ℕ} (a : RectangularPattern N m)
    (i : ℕ) (hi : i < m) :
    RowPadding N (m - i - 1) (a.rightPattern.row (i + 1) hi)
      (a.row (2 * m - i - 1) (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact a.entry_eq_cap _ c.val _ c.isLt (by omega)
  · intro c j hc
    change a.entry (2 * m - i - 1) c.val (by omega) c.isLt =
      a.entry (2 * m - (i + 1)) (j.val + (m - (i + 1))) (by omega) (by omega)
    apply a.toGTPattern.entry_congr <;> omega
  · intro c hc
    exact a.entry_eq_zero _ c.val _ c.isLt (by omega)

theorem upperRow_padding {N m : ℕ} (a : RectangularPattern N m)
    (i : ℕ) (hi : i < m) :
    RowPadding N (m - i - 1) (edgeExtension N (a.rightPattern.row i (by omega)))
      (a.row (2 * m - i - 1 + 1) (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact a.entry_eq_cap _ c.val _ c.isLt (by omega)
  · intro c j hc
    change a.entry (2 * m - i - 1 + 1) c.val (by omega) c.isLt =
      (Fin.cons N (Fin.snoc (a.rightPattern.row i (by omega)) 0) : Fin (i + 2) → ℕ) j
    revert c
    refine Fin.cases ?_ (fun j => ?_) j
    · intro c hc
      rw [Fin.cons_zero]
      exact a.entry_eq_cap _ c.val _ c.isLt (by simp only [Fin.val_zero] at hc; omega)
    · intro c hc
      rw [Fin.cons_succ]
      revert c
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro c hc
        rw [Fin.snoc_last]
        exact a.entry_eq_zero _ c.val _ c.isLt
          (by simp only [Fin.val_succ, Fin.val_last] at hc; omega)
      · intro c hc
        rw [Fin.snoc_castSucc]
        change a.entry (2 * m - i - 1 + 1) c.val (by omega) c.isLt =
          a.entry (2 * m - i) (j.val + (m - i)) (by omega) (by omega)
        apply a.toGTPattern.entry_congr
        · omega
        · simp only [Fin.val_succ, Fin.val_castSucc] at hc
          omega
  · intro c hc
    exact a.entry_eq_zero _ c.val _ c.isLt (by omega)

/-- Lemma 2.7, for arbitrary positive Jack parameter `delta`. -/
theorem upper_branching_product {N m : ℕ} (a : RectangularPattern N m)
    {delta : ℝ} (hd : 0 < delta) (i : ℕ) (hi : i < m) :
    branchingProduct delta (a.row (2 * m - i - 1) (by omega))
      (a.row (2 * m - i - 1 + 1) (by omega)) =
    branchingProduct delta (a.rightPattern.row (i + 1) hi)
      (edgeExtension N (a.rightPattern.row i (by omega))) := by
  exact branchingProduct_padding hd (by omega)
    _ _ _ _ (fun j => a.entry_le _ j.val _ j.isLt)
    (a.lowerRow_padding i hi) (a.upperRow_padding i hi)

end RectangularPattern


end CBetaE

end
