/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PairedSquare

/-! # Reconstructing the discrete constrained pattern from a grid point -/

@[expose] public section

namespace CBetaE.Continuous

def gridLeftRow {N k q : ℕ} (z : GridPoint N k q) (r : ℕ) (hr : r ≤ k * q) : Fin r → ℕ :=
  fun i => naturalRestore z (leftPosition hr i)

def gridRightRow {N k q : ℕ} (z : GridPoint N k q) (r : ℕ) (hr : r ≤ k * q) : Fin r → ℕ :=
  fun i => naturalRestore z (rightPosition hr i)

theorem gridLeftRow_cast {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    (gridLeftRow z r hr i : ℝ) =
      (N : ℝ) * leftRow (restore (scaledCoordinates N z.val)) r hr i :=
  naturalRestore_cast hN z _

theorem gridRightRow_cast {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    (gridRightRow z r hr i : ℝ) =
      (N : ℝ) * rightRow (restore (scaledCoordinates N z.val)) r hr i :=
  naturalRestore_cast hN z _

theorem naturalRestore_le {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (p : SquareIndex (k * q)) : naturalRestore z p ≤ N := by
  have he : (naturalRestore z p : ℤ) = integerRestore N z.val p :=
    Int.toNat_of_nonneg (integerRestore_bounds hN z p).1
  have h : (naturalRestore z p : ℤ) ≤ N := by
    rw [he]
    exact (integerRestore_bounds hN z p).2
  exact_mod_cast h

def gridPaired {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q) : PairedPattern N (k * q) where
  left := {
    row := gridLeftRow z
    interlaces := by
      intro r hr i
      have h := z.property.2.1 r hr i
      constructor
      · have he : (gridLeftRow z (r + 1) hr i.succ : ℝ) ≤
            (gridLeftRow z r (by omega) i : ℝ) := by
          rw [gridLeftRow_cast hN, gridLeftRow_cast hN]
          exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)
        exact_mod_cast he
      · have he : (gridLeftRow z r (by omega) i : ℝ) ≤
            (gridLeftRow z (r + 1) hr i.castSucc : ℝ) := by
          rw [gridLeftRow_cast hN, gridLeftRow_cast hN]
          exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
        exact_mod_cast he }
  right := {
    row := gridRightRow z
    interlaces := by
      intro r hr i
      have h := z.property.2.2 r hr i
      constructor
      · have he : (gridRightRow z (r + 1) hr i.succ : ℝ) ≤
            (gridRightRow z r (by omega) i : ℝ) := by
          rw [gridRightRow_cast hN, gridRightRow_cast hN]
          exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)
        exact_mod_cast he
      · have he : (gridRightRow z r (by omega) i : ℝ) ≤
            (gridRightRow z (r + 1) hr i.castSucc : ℝ) := by
          rw [gridRightRow_cast hN, gridRightRow_cast hN]
          exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
        exact_mod_cast he }
  top_eq := by
    intro i
    change naturalRestore z (leftPosition le_rfl i) = naturalRestore z (rightPosition le_rfl i)
    apply congrArg (naturalRestore z)
    apply Prod.ext <;> apply Fin.ext <;> simp [leftPosition, rightPosition]
  left_le := fun _ _ _ => naturalRestore_le hN z _
  right_le := fun _ _ _ => naturalRestore_le hN z _

theorem gridPaired_constraints {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (z : GridPoint N k q) : IConstraints (gridPaired hN z) := by
  intro j hj hjk
  have hr : 2 * (j * q) ≤ k * q := by nlinarith
  have hl : (∑ i, (gridLeftRow z (2 * (j * q)) hr i : ℝ)) = (N : ℝ) * (j * q : ℕ) := by
    simp_rw [gridLeftRow_cast hN]
    rw [← Finset.mul_sum, restore_leftRow_sum hq _ j hj hjk]
  have ht : (∑ i, (gridRightRow z (2 * (j * q)) hr i : ℝ)) = (N : ℝ) * (j * q : ℕ) := by
    simp_rw [gridRightRow_cast hN]
    rw [← Finset.mul_sum, restore_rightRow_sum hq _ j hj hjk]
  constructor
  · change (∑ i, gridLeftRow z _ _ i) = _
    exact_mod_cast hl
  · change (∑ i, gridRightRow z _ _ i) = _
    exact_mod_cast ht

def gridIPattern {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (z : GridPoint N k q) : IPattern N k q :=
  ⟨gridPaired hN z, gridPaired_constraints hN hq z⟩

theorem pairedSquare_gridPaired {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (p : SquareIndex (k * q)) : pairedSquare (gridPaired hN z) p = naturalRestore z p := by
  unfold pairedSquare
  split_ifs with hp
  · change naturalRestore z (leftPosition _ ⟨p.1.val, _⟩) = _
    apply congrArg (naturalRestore z)
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · dsimp [leftPosition, diagonalNumber]; omega
  · change naturalRestore z (rightPosition _ ⟨k * q - 1 - p.2.val, _⟩) = _
    apply congrArg (naturalRestore z)
    apply Prod.ext <;> apply Fin.ext
    · change k * q - (2 * (k * q) - (diagonalNumber p + 1)) +
          (k * q - 1 - p.2.val) = p.1.val
      have := p.1.isLt; have := p.2.isLt
      unfold diagonalNumber at *
      omega
    · change k * q - 1 - (k * q - 1 - p.2.val) = p.2.val
      have := p.2.isLt
      omega

end CBetaE.Continuous

end
