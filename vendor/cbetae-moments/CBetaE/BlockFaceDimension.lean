/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BlockFaceCoordinates

/-! # The exact tangent dimension and transverse codimension of the bad face -/

@[expose] public section

open Finset

namespace CBetaE.Continuous

theorem block_div_eq {q : ℕ} (hq : 0 < q) (a : ℕ) (i : Fin q) : (a * q + i.val) / q = a := by
  rw [Nat.mul_comm a q, Nat.mul_add_div hq]
  simp only [Nat.div_eq_of_lt i.isLt, add_zero]

theorem block_mod_eq {q : ℕ} (_hq : 0 < q) (a : ℕ) (i : Fin q) : (a * q + i.val) % q = i.val := by
  rw [Nat.mul_comm a q, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt i.isLt

noncomputable def blockSquareEquiv {k q : ℕ} (hq : 0 < q) :
    Fin k × Fin q × Fin q ≃ BlockSquareIndex k q where
  toFun a := ⟨(⟨a.1.val * q + a.2.1.val, by
      have h := Nat.mul_le_mul_right q (by omega : a.1.val + 1 ≤ k)
      nlinarith [a.2.1.isLt]⟩,
    ⟨a.1.val * q + a.2.2.val, by
      have h := Nat.mul_le_mul_right q (by omega : a.1.val + 1 ≤ k)
      nlinarith [a.2.2.isLt]⟩), by
        change (a.1.val * q + a.2.1.val) / q = (a.1.val * q + a.2.2.val) / q
        rw [block_div_eq hq, block_div_eq hq]⟩
  invFun p := (⟨p.val.1.val / q, (Nat.div_lt_iff_lt_mul hq).mpr p.val.1.isLt⟩,
    ⟨p.val.1.val % q, Nat.mod_lt _ hq⟩, ⟨p.val.2.val % q, Nat.mod_lt _ hq⟩)
  left_inv a := by
    apply Prod.ext
    · apply Fin.ext
      exact block_div_eq hq _ _
    · apply Prod.ext <;> apply Fin.ext
      · exact block_mod_eq hq _ _
      · exact block_mod_eq hq _ _
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · dsimp
      have h := Nat.mod_add_div p.val.1.val q
      nlinarith
    · dsimp
      have he : p.val.1.val / q = p.val.2.val / q := p.property
      rw [he]
      have h := Nat.mod_add_div p.val.2.val q
      nlinarith

noncomputable def blockFreeSquareEquiv {k q : ℕ} (hq : 0 < q) : BlockFreeIndex k q ≃ BlockSquareIndex k q where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, fun hp => not_diagonalBlock_of_pivot hq hp p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_blockSquareIndex {k q : ℕ} (hq : 0 < q) : Fintype.card (BlockSquareIndex k q) = k * q ^ 2 := by
  rw [← Fintype.card_congr (blockSquareEquiv (k := k) hq)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_blockFreeIndex {k q : ℕ} (hq : 0 < q) : Fintype.card (BlockFreeIndex k q) = k * q ^ 2 := by
  rw [Fintype.card_congr (blockFreeSquareEquiv hq), card_blockSquareIndex hq]

theorem card_offSquareIndex {k q : ℕ} (hq : 0 < q) : Fintype.card (OffSquareIndex k q) = k * q ^ 2 * (k - 1) := by
  rw [Fintype.card_subtype_compl (IsDiagonalBlock q), card_blockSquareIndex hq]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two (k * q)]
  by_cases hk : k = 0
  · subst k; simp
  · have hk1 : 1 ≤ k := by omega
    have hkk : k ≤ k * k := by nlinarith
    have hkq : k * q ^ 2 ≤ (k * q) ^ 2 := by
      nlinarith [Nat.mul_le_mul_right (q ^ 2) hkk]
    have he : k * q ^ 2 * (k - 1) + k * q ^ 2 = (k * q) ^ 2 := by
      calc
        _ = k * q ^ 2 * ((k - 1) + 1) := by ring
        _ = (k * q) ^ 2 := by rw [Nat.sub_add_cancel hk1]; ring
    have hs := Nat.sub_add_cancel hkq
    nlinarith only [hs, he]

/-- Removing the k diagonal blocks leaves exactly this many normal variables;
all k-1 source pivots lie among those off-block entries. -/
theorem normal_codimension {k q : ℕ} (hq : 0 < q) (hk : 0 < k) :
    Fintype.card (NormalFreeIndex k q) + (k - 1) = Fintype.card (OffSquareIndex k q) := by
  have hsum := Fintype.card_congr (blockFaceIndexEquiv k q)
  rw [Fintype.card_sum, card_blockFreeIndex hq, card_freeIndex hq] at hsum
  rw [card_offSquareIndex hq]
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 ≤ q ^ 2 := by nlinarith
  have hkk : k ≤ k * k := by nlinarith
  have hm : k - 1 ≤ (k * q) ^ 2 := by
    calc
      k - 1 ≤ k := Nat.sub_le _ _
      _ ≤ k * k := hkk
      _ ≤ (k * k) * q ^ 2 := by simpa using Nat.mul_le_mul_left (k * k) hq1
      _ = (k * q) ^ 2 := by ring
  have he : k * q ^ 2 * (k - 1) + k * q ^ 2 = (k * q) ^ 2 := by
    calc
      _ = k * q ^ 2 * ((k - 1) + 1) := by ring
      _ = (k * q) ^ 2 := by rw [Nat.sub_add_cancel hk1]; ring
  omega

theorem normalFreeIndex_nonempty {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) : Nonempty (NormalFreeIndex k q) := by
  apply Fintype.card_pos_iff.mp
  have h := normal_codimension hq (by omega : 0 < k)
  rw [card_offSquareIndex hq] at h
  have hkq : 2 ≤ k * q ^ 2 := by
    have hq1 : 1 ≤ q ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left k hq1
    nlinarith
  have hk1 : 1 ≤ k - 1 := by omega
  nlinarith

end CBetaE.Continuous

end
