/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousBoundary

/-! # Source-domain properties of the continuous coordinate chart -/

@[expose] public section

namespace CBetaE.Continuous

theorem Interlaces.antitone_upper {n : ℕ} {lower : Fin n → ℝ} {upper : Fin (n + 1) → ℝ}
    (h : Interlaces lower upper) : Antitone upper :=
  Fin.antitone_iff_succ_le.mpr fun i => (h i).1.trans (h i).2

theorem leftRow_antitone {k q : ℕ} {x : FreeIndex k q → ℝ} (hx : x ∈ region k q)
    (r : ℕ) (hr : r ≤ k * q) : Antitone (leftRow (restore x) r hr) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact (hx.2.1 r (by omega)).antitone_upper

theorem rightRow_antitone {k q : ℕ} {x : FreeIndex k q → ℝ} (hx : x ∈ region k q)
    (r : ℕ) (hr : r ≤ k * q) : Antitone (rightRow (restore x) r hr) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact (hx.2.2 r (by omega)).antitone_upper

/-- The endpoint extension in equation (15), including the empty row. -/
def edgeExtension {r : ℕ} (y : Fin r → ℝ) : Fin (r + 2) → ℝ :=
  Fin.cons 1 (Fin.snoc y 0)

theorem interlaces_edgeExtension {r : ℕ} {y : Fin r → ℝ} {z : Fin (r + 1) → ℝ}
    (hi : Interlaces y z) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    Interlaces z (edgeExtension y) := by
  intro i
  constructor
  · change (Fin.snoc y 0 : Fin (r + 1) → ℝ) i ≤ z i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact (hz _).1
    · rw [Fin.snoc_castSucc]
      exact (hi j).2
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [edgeExtension, Fin.castSucc_zero, Fin.cons_zero] using (hz 0).2
    · simpa only [edgeExtension, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
        using (hi j).1

/-- A square array belongs to the source domain exactly when its free coordinates do.
The premise is the literal source row-sum condition, not a convergence input. -/
theorem sourceDomain_iff {k q : ℕ} (hq : 0 < q) (y : SquareIndex (k * q) → ℝ)
    (hy : HasRowConstraints k q y) :
    restrict y ∈ region k q ↔
      (∀ p, 0 ≤ y p ∧ y p ≤ 1) ∧
      (∀ r (hr : r < k * q),
        Interlaces (leftRow y r (by omega)) (leftRow y (r + 1) hr)) ∧
      (∀ r (hr : r < k * q),
        Interlaces (rightRow y r (by omega)) (rightRow y (r + 1) hr)) := by
  have he := restore_restrict y ((diagonalConstraints_iff_rowConstraints hq y).mpr hy)
  unfold region
  simp only [Set.mem_ofPred_eq, he]

end CBetaE.Continuous

end
