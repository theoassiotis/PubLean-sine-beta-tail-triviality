/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.InterlacingResidueInjectivity

/-! # Alternating signs at strictly ordered interpolation nodes -/

@[expose] public section

open Finset

namespace CBetaE

theorem prod_sign_cut (n : ℕ) : ∀ i : Fin (n + 1),
    (∏ j : Fin n, if j.val < i.val then (-1 : ℝ) else 1) = (-1 : ℝ) ^ i.val := by
  induction n with
  | zero => intro i; have hi : i = 0 := Fin.eq_zero i; subst i; simp
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
        Nat.zero_lt_succ, ite_true, Nat.succ_lt_succ_iff]
      rw [ih i, pow_succ]
      ring

theorem interlacing_denominator_sign {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, (z i - z j)) =
      (-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, |z i - z j| := by
  rw [prod_erase_eq_prod_succAbove, prod_erase_eq_prod_succAbove]
  have he (j : Fin n) : z i - z (i.succAbove j) =
      (if j.val < i.val then (-1 : ℝ) else 1) * |z i - z (i.succAbove j)| := by
    by_cases hj : j.val < i.val
    · have hj' : j.castSucc < i := hj
      rw [Fin.succAbove_of_castSucc_lt i j hj']
      rw [ite_eq_left hj, abs_of_neg (sub_neg.mpr (hz hj'))]
      ring
    · have hj' : i ≤ j.castSucc := le_of_not_gt hj
      have hij : i < j.succ := by
        change i.val < j.val + 1
        have h : i.val ≤ j.val := hj'
        omega
      rw [Fin.succAbove_of_le_castSucc i j hj', ite_eq_right hj,
        abs_of_pos (sub_pos.mpr (hz hij)), one_mul]
  calc
    _ = ∏ j : Fin n, (if j.val < i.val then (-1 : ℝ) else 1) *
        |z i - z (i.succAbove j)| := Finset.prod_congr rfl (fun j _ => he j)
    _ = _ := by rw [Finset.prod_mul_distrib, prod_sign_cut]

theorem interlacing_denominator_abs_product_pos {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (i : Fin (n + 1)) : 0 < ∏ j ∈ Finset.univ.erase i, |z i - z j| := by
  apply Finset.prod_pos
  intro j hj
  apply abs_pos.mpr
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hz.injective h).symm)

/-- Consecutive values of the nodal polynomial's derivative have opposite signs. -/
theorem interlacing_adjacent_denominators_mul_neg {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z j)) *
      (∏ j ∈ Finset.univ.erase i.succ, (z i.succ - z j)) < 0 := by
  have hsign : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (i.val + 1) = -1 := by
    have hsq : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [pow_succ]
    nlinarith
  rw [interlacing_denominator_sign hz i.castSucc, interlacing_denominator_sign hz i.succ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  calc
    _ = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (i.val + 1)) *
        ((∏ j ∈ Finset.univ.erase i.castSucc, |z i.castSucc - z j|) *
          (∏ j ∈ Finset.univ.erase i.succ, |z i.succ - z j|)) := by ring
    _ = - ((∏ j ∈ Finset.univ.erase i.castSucc, |z i.castSucc - z j|) *
          (∏ j ∈ Finset.univ.erase i.succ, |z i.succ - z j|)) := by rw [hsign]; ring
    _ < 0 := neg_neg_of_pos (mul_pos (interlacing_denominator_abs_product_pos hz i.castSucc)
      (interlacing_denominator_abs_product_pos hz i.succ))

end CBetaE

end
