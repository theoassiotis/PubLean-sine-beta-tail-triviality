/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AngularProjection
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Repeated angular variables in the Jack branching formula

Finite blocks are represented by an explicit index equivalence. The frequency
calculation telescopes actual row-sum increments, including all boundary cuts.
-/

@[expose] public section

namespace CBetaE

namespace GTPattern

/-- Sum of the integer exponents over a consecutive block of rows. -/
theorem sum_rowIncrement_block {h : ℕ} (a : GTPattern h) (b s : ℕ)
    (hs : b + s ≤ h) :
    (∑ j : Fin s, (a.rowIncrement ⟨b + j.val, by omega⟩ : ℤ)) =
      (rowSum (a.row (b + s) hs) : ℤ) - rowSum (a.row b (by omega)) := by
  induction s with
  | zero => simp only [Fin.sum_univ_zero, Nat.add_zero, sub_self]
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin s, (a.rowIncrement ⟨b + j.val, by omega⟩ : ℤ)) +
      (a.rowIncrement ⟨b + s, by omega⟩ : ℤ) = _
    rw [ih (by omega), a.rowIncrement_int]
    have he := a.rowSum_congr (by omega) hs (by omega : b + s + 1 = b + (s + 1))
    change (rowSum (a.row (b + s) (by omega)) : ℤ) - rowSum (a.row b (by omega)) +
      ((rowSum (a.row (b + s + 1) (by omega)) : ℤ) - rowSum (a.row (b + s) (by omega))) = _
    rw [he]
    omega

end GTPattern

/-- The row-variable index of a position in a block of `2*q` repetitions. -/
def blockIndexEquiv (k q : ℕ) : Fin k × Fin (2 * q) ≃ Fin (2 * (k * q)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_left_comm k 2 q))

/-- Repeat each angular variable exactly `2*q` times, in source order. -/
noncomputable def repeatedPoints {k : ℕ} (q : ℕ) (t : Fin k → Angle) :
    Fin (2 * (k * q)) → ℂ :=
  fun r => unitPoint (t ((blockIndexEquiv k q).symm r).1)

theorem blockIndex_val {k q : ℕ} (j : Fin k) (l : Fin (2 * q)) :
    (blockIndexEquiv k q (j, l)).val = 2 * (j.val * q) + l.val := by
  change l.val + (2 * q) * j.val = _
  ring

theorem fourier_eq_zpow (n : ℤ) (t : Angle) : fourier n t = unitPoint t ^ n := by
  simp only [fourier_apply, unitPoint, AddCircle.toCircle_zsmul, Circle.coe_zpow,
    zpow_one]

theorem unitPoint_ne_zero (t : Angle) : unitPoint t ≠ 0 := by
  intro h
  have hn := norm_unitPoint t
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

namespace RectangularPattern

/-- Telescoping gives the block frequency used by Fourier projection. -/
theorem blockFrequency_eq_increment_sum {N k q : ℕ} (a : RectangularPattern N (k * q))
    (j : Fin k) :
    a.blockFrequency j =
      (∑ l : Fin (2 * q), (a.toGTPattern.rowIncrement (blockIndexEquiv k q (j, l)) : ℤ)) -
        (N * q : ℕ) := by
  have hj : 2 * ((j.val + 1) * q) ≤ 2 * (k * q) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q j.isLt)
  have hb : 2 * (j.val * q) + 2 * q ≤ 2 * (k * q) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_add] using hj
  have hs := a.toGTPattern.sum_rowIncrement_block (2 * (j.val * q)) (2 * q) hb
  have hsum : (∑ l : Fin (2 * q),
      (a.toGTPattern.rowIncrement (blockIndexEquiv k q (j, l)) : ℤ)) =
      ∑ l : Fin (2 * q), (a.toGTPattern.rowIncrement ⟨2 * (j.val * q) + l.val, by omega⟩ : ℤ) := by
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    exact Fin.ext (blockIndex_val j l)
  rw [hsum, hs]
  have hr := a.toGTPattern.rowSum_congr hb hj
    (by simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add])
  rw [hr]
  unfold blockFrequency cutDeviation
  push_cast
  ring

/-- Grouping the repeated variables yields the source frequency monomial. -/
theorem grouped_monomial {N k q : ℕ} (a : RectangularPattern N (k * q))
    (t : Fin k → Angle) :
    (∏ r, repeatedPoints q t r ^ a.toGTPattern.rowIncrement r) /
      (∏ j, unitPoint (t j) ^ (N * q)) = torusCharacter a.blockFrequency t := by
  classical
  have hp : (∏ r, repeatedPoints q t r ^ a.toGTPattern.rowIncrement r) =
      ∏ j : Fin k, unitPoint (t j) ^
        (∑ l : Fin (2 * q), a.toGTPattern.rowIncrement (blockIndexEquiv k q (j, l))) := by
    rw [← Equiv.prod_comp (blockIndexEquiv k q), Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    simp only [repeatedPoints, Equiv.symm_apply_apply]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hp, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_eq_zpow, a.blockFrequency_eq_increment_sum]
  rw [zpow_sub₀ (unitPoint_ne_zero (t j))]
  simp only [← Nat.cast_sum, zpow_natCast]

end RectangularPattern

/-- The actual rectangular Jack evaluation divided by the source phase factor. -/
noncomputable def jackMomentIntegrand (N k q : ℕ) (beta : ℝ) (hb : 0 < beta)
    (t : Fin k → Angle) : ℂ :=
  jackEvaluation (2 / beta) (div_pos (by norm_num) hb) (rectangularSignature N (k * q))
    (repeatedPoints q t) / ∏ j, unitPoint (t j) ^ (N * q)

/-- Identification of the explicit Fourier series with the source Jack expression. -/
theorem jackMomentIntegrand_eq_fourierSeries (N k q : ℕ) {beta : ℝ} (hb : 0 < beta)
    (t : Fin k → Angle) :
    jackMomentIntegrand N k q beta hb t = rectangularFourierSeries N k q (2 / beta) t := by
  unfold jackMomentIntegrand
  rw [jackEvaluation_rectangular, Finset.sum_div]
  unfold rectangularFourierSeries
  apply Finset.sum_congr rfl
  intro a _
  unfold jackMonomial
  rw [mul_div_assoc, a.grouped_monomial]

end CBetaE

end
