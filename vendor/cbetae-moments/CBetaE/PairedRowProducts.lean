/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayCoordinateSplit

/-! # The source edge lower rows enumerate every square entry once -/

@[expose] public section

namespace CBetaE.Continuous

theorem paired_row_product {m : ℕ} (y : SquareIndex m → ℝ) (f : ℝ → ℝ) :
    (∏ r : Fin m, ∏ i : Fin r.val, f (leftRow y r.val (by omega) i)) *
      (∏ r : Fin m, ∏ i : Fin (r.val + 1), f (rightRow y (r.val + 1) r.isLt i)) =
        ∏ p : SquareIndex m, f (y p) := by
  let R (r : Fin (m + 1)) : ℝ := ∏ i : Fin r.val, f (rightRow y r.val (by omega) i)
  have hs := Fin.prod_univ_succ R
  have hl := Fin.prod_univ_castSucc R
  have hR0 : R 0 = 1 := by
    dsimp only [R]
    apply Finset.prod_eq_one
    intro i _
    have hi := i.isLt
    simp only [Fin.val_zero, Nat.not_lt_zero] at hi
  rw [hR0, one_mul] at hs
  have hR : (∏ r : Fin m, ∏ i : Fin (r.val + 1), f (rightRow y (r.val + 1) r.isLt i)) =
      (∏ r : Fin m, ∏ i : Fin r.val, f (rightRow y r.val (by omega) i)) *
        ∏ i : Fin m, f (rightRow y m le_rfl i) := by
    simpa only [R, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul] using hs.symm.trans hl
  have h := (splitArrayIndexEquiv m).prod_comp (fun p => f (y p))
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, splitArrayIndexEquiv_apply,
    splitArrayPosition] at h
  rw [hR, ← middle_row_eq]
  change (∏ r : Fin m, ∏ i : Fin r.val, f (leftRow y r.val (by omega) i)) *
    ((∏ r : Fin m, ∏ i : Fin r.val, f (rightRow y r.val (by omega) i)) *
      ∏ i : Fin m, f (leftRow y m le_rfl i)) = _
  rw [← h]
  unfold leftRow rightRow
  ring

end CBetaE.Continuous

end
