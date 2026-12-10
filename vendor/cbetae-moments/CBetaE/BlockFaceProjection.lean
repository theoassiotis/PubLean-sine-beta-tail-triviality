/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousSourceDomain

/-! # The source face outside k disjoint diagonal q-by-q squares -/

@[expose] public section

open Finset

namespace CBetaE.Continuous

def IsDiagonalBlock {m : ℕ} (q : ℕ) (p : SquareIndex m) : Prop := p.1.val / q = p.2.val / q

instance {m q : ℕ} : DecidablePred (IsDiagonalBlock (m := m) q) := by
  intro p
  unfold IsDiagonalBlock
  infer_instance

/-- Keep the k diagonal blocks; set the entries above/below them to 1/0. -/
def blockClipValue (a b : ℕ) (x : ℝ) : ℝ := if a = b then x else if a < b then 1 else 0

def blockFaceArray {m : ℕ} (q : ℕ) (y : SquareIndex m → ℝ) (p : SquareIndex m) : ℝ :=
  blockClipValue (p.1.val / q) (p.2.val / q) (y p)

theorem blockClipValue_bounds (a b : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ blockClipValue a b x ∧ blockClipValue a b x ≤ 1 := by
  unfold blockClipValue
  split_ifs <;> first | exact hx | norm_num

theorem blockClipValue_mono {a b c d : ℕ} {x y : ℝ}
    (ha : c ≤ a) (hb : b ≤ d) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hxy : x ≤ y) :
    blockClipValue a b x ≤ blockClipValue c d y := by
  unfold blockClipValue
  split_ifs <;> first | omega | linarith

theorem blockClipValue_swap {a b : ℕ} (hab : a ≠ b) (x y : ℝ) :
    blockClipValue a b x + blockClipValue b a y = 1 := by
  unfold blockClipValue
  split_ifs <;> first | omega | norm_num

/-- A sum-constraint diagonal runs between, rather than through, the diagonal blocks. -/
theorem not_diagonalBlock_on_constraint {m q : ℕ} (hq : 0 < q) (p : SquareIndex m)
    (j : ℕ) (hj : diagonalNumber p + 1 = 2 * (j * q)) : ¬ IsDiagonalBlock q p := by
  intro he
  let a := p.1.val / q
  have he' : p.2.val / q = a := he.symm
  have hlo₁ : a * q ≤ p.1.val := Nat.div_mul_le_self _ _
  have hlo₂ : a * q ≤ p.2.val := by rw [← he']; exact Nat.div_mul_le_self _ _
  have hhi₁ : p.1.val < (a + 1) * q := by
    have hm := Nat.mod_lt p.1.val hq
    have hd := Nat.mod_add_div p.1.val q
    dsimp only [a]
    nlinarith
  have hhi₂ : p.2.val < (a + 1) * q := by
    have hm := Nat.mod_lt p.2.val hq
    have hd := Nat.mod_add_div p.2.val q
    rw [he'] at hd
    nlinarith
  unfold diagonalNumber at hj
  rcases le_or_gt j a with hja | haj
  · have hm := Nat.mul_le_mul_right q hja
    omega
  · have hm := Nat.mul_le_mul_right q (by omega : a + 1 ≤ j)
    nlinarith only [hhi₁, hhi₂, hj, hm]

theorem not_diagonalBlock_of_pivot {k q : ℕ} (hq : 0 < q) {p : SquareIndex (k * q)}
    (hp : IsPivot k q p) : ¬ IsDiagonalBlock q p := by
  obtain ⟨j, hj⟩ := hp.2
  exact not_diagonalBlock_on_constraint hq p (j.val + 1) hj

theorem blockFaceArray_constraints {k q : ℕ} (hq : 0 < q) (y : SquareIndex (k * q) → ℝ) :
    HasDiagonalConstraints k q (blockFaceArray q y) := by
  intro p hp
  obtain ⟨j, hj⟩ := hp.2
  have hOff (z : SquareIndex (k * q)) (hz : z ∈ diagonal p) : ¬ IsDiagonalBlock q z := by
    have he := (Finset.mem_filter.mp hz).2
    exact not_diagonalBlock_on_constraint hq z (j.val + 1) (by omega)
  have hswap : (∑ z ∈ diagonal p, blockFaceArray q y z) =
      ∑ z ∈ diagonal p, blockFaceArray q y (z.2, z.1) := by
    apply Finset.sum_equiv (Equiv.prodComm _ _)
    · intro z
      unfold diagonal
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (z.1.val + z.2.val = diagonalNumber p) ↔ (z.2.val + z.1.val = diagonalNumber p)
      omega
    · intro z _
      rfl
  have hpair : (∑ z ∈ diagonal p, (blockFaceArray q y z + blockFaceArray q y (z.2, z.1))) =
      (diagonalSize p : ℝ) := by
    calc
      _ = ∑ _z ∈ diagonal p, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact blockClipValue_swap (hOff z hz) _ _
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_diagonal]
  rw [Finset.sum_add_distrib, ← hswap] at hpair
  linarith

noncomputable def blockFace {k q : ℕ} (x : FreeIndex k q → ℝ) : FreeIndex k q → ℝ :=
  restrict (blockFaceArray q (restore x))

theorem restore_blockFace {k q : ℕ} (hq : 0 < q) (x : FreeIndex k q → ℝ) :
    restore (blockFace x) = blockFaceArray q (restore x) :=
  restore_restrict _ (blockFaceArray_constraints hq _)

theorem blockFaceArray_le {m q : ℕ} (y : SquareIndex m → ℝ) {p z : SquareIndex m}
    (hp : 0 ≤ y p ∧ y p ≤ 1) (hz : 0 ≤ y z ∧ y z ≤ 1)
    (h₁ : z.1.val ≤ p.1.val) (h₂ : p.2.val ≤ z.2.val) (hy : y p ≤ y z) :
    blockFaceArray q y p ≤ blockFaceArray q y z :=
  blockClipValue_mono (Nat.div_le_div_right h₁) (Nat.div_le_div_right h₂) hp hz hy

/-- The face projection preserves all source inequalities and sum constraints. -/
theorem blockFace_mem_region {k q : ℕ} (hq : 0 < q) {x : FreeIndex k q → ℝ}
    (hx : x ∈ region k q) : blockFace x ∈ region k q := by
  unfold region
  simp only [Set.mem_ofPred_eq, restore_blockFace hq]
  refine ⟨fun p => blockClipValue_bounds _ _ (hx.1 p), ?_, ?_⟩
  · intro r hr i
    constructor
    · change blockFaceArray q (restore x) _ ≤ blockFaceArray q (restore x) _
      apply blockFaceArray_le _ (hx.1 _) (hx.1 _) (by dsimp; omega) (by dsimp; omega)
      exact (hx.2.1 r hr i).1
    · change blockFaceArray q (restore x) _ ≤ blockFaceArray q (restore x) _
      apply blockFaceArray_le _ (hx.1 _) (hx.1 _) (by dsimp; omega) (by dsimp; omega)
      exact (hx.2.1 r hr i).2
  · intro r hr i
    constructor
    · change blockFaceArray q (restore x) _ ≤ blockFaceArray q (restore x) _
      apply blockFaceArray_le _ (hx.1 _) (hx.1 _) (by dsimp; omega) (by dsimp; omega)
      exact (hx.2.2 r hr i).1
    · change blockFaceArray q (restore x) _ ≤ blockFaceArray q (restore x) _
      apply blockFaceArray_le _ (hx.1 _) (hx.1 _) (by dsimp; omega) (by dsimp; omega)
      exact (hx.2.2 r hr i).2

end CBetaE.Continuous

end
