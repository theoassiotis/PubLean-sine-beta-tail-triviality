/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousSourceDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

                                                                        

@[expose] public section

namespace CBetaE.Continuous

/-- Every pivot lies on an even-length row, including the shared middle row. -/
theorem diagonalSize_even_of_pivot {k q : ℕ} {p : SquareIndex (k * q)}
    (hp : IsPivot k q p) : Even (diagonalSize p) := by
  obtain ⟨j, hj⟩ := hp.2
  have hb : (j.val + 1) * q ≤ k * q :=
    Nat.mul_le_mul_right q (by have := j.isLt; omega)
  unfold diagonalSize
  split_ifs with h
  · exact ⟨(j.val + 1) * q, by omega⟩
  · exact ⟨k * q - (j.val + 1) * q, by omega⟩

/-- Scale integer free coordinates by the positive lattice denominator. -/
noncomputable def scaledCoordinates {k q : ℕ} (N : ℕ) (z : FreeIndex k q → ℤ) :
    FreeIndex k q → ℝ := fun p => (z p : ℝ) / N

/-- Restore pivots over the integers using the exact integral row-sum target. -/
def integerRestore {k q : ℕ} (N : ℕ) (z : FreeIndex k q → ℤ)
    (p : SquareIndex (k * q)) : ℤ :=
  if hp : IsPivot k q p then
    (N : ℤ) * (diagonalSize p / 2 : ℕ) -
      ∑ t : ((diagonal p).erase p : Finset (SquareIndex (k * q))),
        z ⟨t.val, nonpivot_of_other hp t.property⟩
  else z ⟨p, hp⟩

/-- Affine reconstruction commutes exactly with scaling the integer lattice. -/
theorem integerRestore_cast {k q N : ℕ} (hN : 0 < N) (z : FreeIndex k q → ℤ)
    (p : SquareIndex (k * q)) :
    (integerRestore N z p : ℝ) = (N : ℝ) * restore (scaledCoordinates N z) p := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold integerRestore restore scaledCoordinates
  split_ifs with hp
  · obtain ⟨d, hd⟩ := diagonalSize_even_of_pivot hp
    have he : diagonalSize p / 2 = d := by omega
    rw [he, hd]
    push_cast
    rw [← Finset.sum_div]
    field_simp
    ring
  · field_simp

                                                                                  
                                                                                 
def GridPoint (N k q : ℕ) :=
  {z : FreeIndex k q → ℤ // scaledCoordinates N z ∈ region k q}

theorem integerRestore_bounds {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (p : SquareIndex (k * q)) :
    0 ≤ integerRestore N z.val p ∧ integerRestore N z.val p ≤ N := by
  have hb := z.property.1 p
  have he := integerRestore_cast hN z.val p
  constructor
  · have h : (0 : ℝ) ≤ (integerRestore N z.val p : ℝ) := by
      rw [he]
      exact mul_nonneg (Nat.cast_nonneg N) hb.1
    exact_mod_cast h
  · have h : (integerRestore N z.val p : ℝ) ≤ (N : ℝ) := by
      rw [he]
      nlinarith
    exact_mod_cast h

/-- The natural-valued restored array used to recover a discrete paired pattern. -/
def naturalRestore {N k q : ℕ} (z : GridPoint N k q) (p : SquareIndex (k * q)) : ℕ :=
  (integerRestore N z.val p).toNat

theorem naturalRestore_cast {N k q : ℕ} (hN : 0 < N) (z : GridPoint N k q)
    (p : SquareIndex (k * q)) :
    (naturalRestore z p : ℝ) = (N : ℝ) * restore (scaledCoordinates N z.val) p := by
  rw [← integerRestore_cast hN]
  unfold naturalRestore
  exact_mod_cast Int.toNat_of_nonneg (integerRestore_bounds hN z p).1

end CBetaE.Continuous

end
