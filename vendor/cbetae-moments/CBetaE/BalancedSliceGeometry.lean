/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BalancedCornerCoordinates
public import CBetaE.Lemma35

/-! # Covering the balanced slice by one endpoint corner and two regular charts -/

@[expose] public section

open Finset

namespace CBetaE

/-- The q-th and (q+1)-st coordinates are the only chart changes needed away
from the binary corner. -/
def middleLeftIndex (n : ℕ) : Fin (2 * (n + 1)) := ⟨n, by omega⟩
def middleRightIndex (n : ℕ) : Fin (2 * (n + 1)) := ⟨n + 1, by omega⟩

noncomputable def regularSliceMargin (n : ℕ) : ℝ := min (1 / 4) (1 / ((n : ℝ) + 2))

def inBalancedCorner (n : ℕ) (z : Fin (2 * (n + 1)) → ℝ) : Prop :=
  3 / 4 < z (middleLeftIndex n) ∧ z (middleRightIndex n) < 1 / 4

theorem sum_ite_lt_fin {m : ℕ} (j : Fin m) (a b : ℝ) :
    (∑ i : Fin m, if i < j then a else b) = (j.val : ℝ) * a + ((m - j.val : ℕ) : ℝ) * b := by
  have hL : Finset.univ.filter (fun i : Fin m => i < j) = Finset.Iio j := by ext i; simp
  have hR : Finset.univ.filter (fun i : Fin m => ¬ i < j) = Finset.univ \ Finset.Iio j := by ext i; simp
  rw [Finset.sum_ite, hL, hR]
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

theorem sum_ite_le_fin {m : ℕ} (j : Fin m) (a b : ℝ) :
    (∑ i : Fin m, if i ≤ j then a else b) = ((j.val + 1 : ℕ) : ℝ) * a + ((m - (j.val + 1) : ℕ) : ℝ) * b := by
  have hL : Finset.univ.filter (fun i : Fin m => i ≤ j) = Finset.Iic j := by ext i; simp
  have hR : Finset.univ.filter (fun i : Fin m => ¬ i ≤ j) = Finset.univ \ Finset.Iic j := by ext i; simp
  rw [Finset.sum_ite, hL, hR]
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

theorem ordered_trace_coordinate_bounds {m : ℕ} {z : Fin m → ℝ}
    (hz : z ∈ closedOrderedUnitRegion m) (j : Fin m) :
    (∑ i, z i) ≤ (j.val : ℝ) + ((m - j.val : ℕ) : ℝ) * z j ∧
      ((j.val + 1 : ℕ) : ℝ) * z j ≤ ∑ i, z i := by
  constructor
  · calc
      _ ≤ ∑ i : Fin m, if i < j then (1 : ℝ) else z j := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · exact (hz.2 i).2
        · exact hz.1 (le_of_not_gt h)
      _ = _ := by rw [sum_ite_lt_fin, mul_one]
  · calc
      _ = ∑ i : Fin m, if i ≤ j then z j else (0 : ℝ) := by rw [sum_ite_le_fin, mul_zero, add_zero]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · exact hz.1 h
        · exact (hz.2 i).1

theorem balanced_middle_bounds (n : ℕ) {z : Fin (2 * (n + 1)) → ℝ}
    (hz : z ∈ closedOrderedUnitRegion (2 * (n + 1))) (hs : ∑ i, z i = (n + 1 : ℕ)) :
    1 / ((n : ℝ) + 2) ≤ z (middleLeftIndex n) ∧
      z (middleRightIndex n) ≤ 1 - 1 / ((n : ℝ) + 2) := by
  have hL := (ordered_trace_coordinate_bounds hz (middleLeftIndex n)).1
  have hR := (ordered_trace_coordinate_bounds hz (middleRightIndex n)).2
  rw [hs] at hL hR
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hLn : (2 * (n + 1) - n : ℕ) = n + 2 := by omega
  dsimp only [middleLeftIndex, middleRightIndex] at hL hR
  rw [hLn] at hL
  push_cast at hL hR
  change 1 / ((n : ℝ) + 2) ≤ z ⟨n, by omega⟩ ∧ z ⟨n + 1, by omega⟩ ≤ 1 - 1 / ((n : ℝ) + 2)
  constructor
  · exact (div_le_iff₀ hd).mpr (by nlinarith only [hL])
  · apply (le_sub_iff_add_le).mpr
    have hdiv : ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) = 1 := by field_simp
    nlinarith only [hR, hdiv, hd]

theorem balanced_regular_or_corner (n : ℕ) {z : Fin (2 * (n + 1)) → ℝ}
    (hz : z ∈ closedOrderedUnitRegion (2 * (n + 1))) (hs : ∑ i, z i = (n + 1 : ℕ)) :
    inBalancedCorner n z ∨
      (regularSliceMargin n ≤ z (middleLeftIndex n) ∧ z (middleLeftIndex n) ≤ 1 - regularSliceMargin n) ∨
      (regularSliceMargin n ≤ z (middleRightIndex n) ∧ z (middleRightIndex n) ≤ 1 - regularSliceMargin n) := by
  have h := balanced_middle_bounds n hz hs
  have he₁ : regularSliceMargin n ≤ 1 / 4 := min_le_left _ _
  have he₂ : regularSliceMargin n ≤ 1 / ((n : ℝ) + 2) := min_le_right _ _
  by_cases hc : inBalancedCorner n z
  · exact Or.inl hc
  · right
    unfold inBalancedCorner at hc
    by_cases hL : z (middleLeftIndex n) ≤ 3 / 4
    · exact Or.inl ⟨he₂.trans h.1, by linarith⟩
    · have hR : 1 / 4 ≤ z (middleRightIndex n) := by
        by_contra hn
        exact hc ⟨lt_of_not_ge hL, lt_of_not_ge hn⟩
      exact Or.inr ⟨he₁.trans hR, h.2.trans (by linarith)⟩

theorem regularSliceMargin_pos (n : ℕ) : 0 < regularSliceMargin n :=
  lt_min (by norm_num) (by positivity)

end CBetaE

end
