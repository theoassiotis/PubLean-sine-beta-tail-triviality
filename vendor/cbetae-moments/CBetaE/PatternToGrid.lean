/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GridToPattern

/-! # Scaling a discrete pattern into the exact continuous grid -/

@[expose] public section

namespace CBetaE.Continuous

noncomputable def normalisedSquare {N m : ℕ} (a : PairedPattern N m) : SquareIndex m → ℝ :=
  fun p => (pairedSquare a p : ℝ) / N

theorem leftRow_normalisedSquare {N m : ℕ} (a : PairedPattern N m)
    (r : ℕ) (hr : r ≤ m) (i : Fin r) :
    leftRow (normalisedSquare a) r hr i = (a.left.row r hr i : ℝ) / N := by
  change (pairedSquare a (leftPosition hr i) : ℝ) / N = _
  rw [pairedSquare_left]

theorem rightRow_normalisedSquare {N m : ℕ} (a : PairedPattern N m)
    (r : ℕ) (hr : r ≤ m) (i : Fin r) :
    rightRow (normalisedSquare a) r hr i = (a.right.row r hr i : ℝ) / N := by
  change (pairedSquare a (rightPosition hr i) : ℝ) / N = _
  rw [pairedSquare_right]

theorem normalisedSquare_rowConstraints {N k q : ℕ} (hN : 0 < N)
    (a : IPattern N k q) : HasRowConstraints k q (normalisedSquare a.val) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  intro j hj hjk
  have ha := a.property j hj hjk
  have hl : (∑ i, (a.val.left.row (2 * (j * q)) (by nlinarith) i : ℝ)) =
      (N : ℝ) * (j * q : ℕ) := by exact_mod_cast ha.1
  have hr : (∑ i, (a.val.right.row (2 * (j * q)) (by nlinarith) i : ℝ)) =
      (N : ℝ) * (j * q : ℕ) := by exact_mod_cast ha.2
  constructor
  · simp_rw [leftRow_normalisedSquare, ← Finset.sum_div]
    rw [hl]
    field_simp
  · simp_rw [rightRow_normalisedSquare, ← Finset.sum_div]
    rw [hr]
    field_simp

theorem normalisedSquare_mem_region {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) : restrict (normalisedSquare a.val) ∈ region k q := by
  have hN' : (0 : ℝ) < N := by positivity
  apply (sourceDomain_iff hq _ (normalisedSquare_rowConstraints hN a)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold normalisedSquare
    constructor
    · positivity
    · apply (div_le_one hN').mpr
      exact_mod_cast pairedSquare_le a.val p
  · intro r hr i
    have h := a.val.left.interlaces r hr i
    constructor
    · rw [leftRow_normalisedSquare, leftRow_normalisedSquare]
      apply (div_le_div_iff_of_pos_right hN').mpr
      exact_mod_cast h.1
    · rw [leftRow_normalisedSquare, leftRow_normalisedSquare]
      apply (div_le_div_iff_of_pos_right hN').mpr
      exact_mod_cast h.2
  · intro r hr i
    have h := a.val.right.interlaces r hr i
    constructor
    · rw [rightRow_normalisedSquare, rightRow_normalisedSquare]
      apply (div_le_div_iff_of_pos_right hN').mpr
      exact_mod_cast h.1
    · rw [rightRow_normalisedSquare, rightRow_normalisedSquare]
      apply (div_le_div_iff_of_pos_right hN').mpr
      exact_mod_cast h.2

noncomputable def patternGrid {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) : GridPoint N k q :=
  ⟨fun p => (pairedSquare a.val p.val : ℤ), by
    have he : scaledCoordinates N (fun p : FreeIndex k q => (pairedSquare a.val p.val : ℤ)) =
        restrict (normalisedSquare a.val) := by
      funext p
      simp [scaledCoordinates, restrict, normalisedSquare]
    rw [he]
    exact normalisedSquare_mem_region hN hq a⟩

theorem scaledCoordinates_patternGrid {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) :
    scaledCoordinates N (patternGrid hN hq a).val = restrict (normalisedSquare a.val) := by
  funext p
  simp [patternGrid, scaledCoordinates, restrict, normalisedSquare]

theorem restore_patternGrid {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) :
    restore (scaledCoordinates N (patternGrid hN hq a).val) = normalisedSquare a.val := by
  rw [scaledCoordinates_patternGrid]
  exact restore_restrict _
    ((diagonalConstraints_iff_rowConstraints hq _).mpr (normalisedSquare_rowConstraints hN a))

end CBetaE.Continuous

end
