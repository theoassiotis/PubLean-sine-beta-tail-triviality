/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GridRiemann

                                                                

                                                                              
                                                                         
  

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CBetaE.Continuous

theorem paired_weight_one {N m : ℕ} (a : PairedPattern N m) : a.weight 1 = 1 := by
  have hl : a.left.weight 1 = 1 := by
    apply Finset.prod_eq_one
    intro r _
    exact branchingProduct_one (a.left.antitone_row r.val (by omega))
      (a.left.interlaces r.val r.isLt)
  unfold PairedPattern.weight
  rw [hl, one_mul]
  apply Finset.prod_eq_one
  intro r _
  exact branchingProduct_one (a.right.antitone_row (r.val + 1) r.isLt)
    (CBetaE.interlaces_edgeExtension (a.right.interlaces r.val r.isLt)
      (a.right_le (r.val + 1) r.isLt))

theorem moment_two_eq_card {N k q : ℕ} (hN : 0 < N) (hk : 0 < k) (hq : 0 < q)
    (hM : ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q 2 (by norm_num) t : ℂ) =
        jackMomentIntegrand N k q 2 (by norm_num) t) :
    cbetaMoment N k q 2 (by norm_num) = (Nat.card (IPattern N k q) : ℝ) := by
  have hp := proposition_2_8 N k q hN hk hq (beta := 2) (by norm_num) hM
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hp
  calc
    cbetaMoment N k q 2 (by norm_num) = ∑ a : IPattern N k q, a.val.weight 1 := hp
    _ = ∑ _a : IPattern N k q, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      exact paired_weight_one a.val
    _ = (Nat.card (IPattern N k q) : ℝ) := by simp [Nat.card_eq_fintype_card]

                                                                                 
theorem moment_limit_beta_two (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hM : ∀ N : ℕ, 0 < N → ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q 2 (by norm_num) t : ℂ) =
        jackMomentIntegrand N k q 2 (by norm_num) t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / (2 : ℝ) * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q 2 (by norm_num)) atTop
      (𝓝 (leadingCoefficient k q 2 (by norm_num)).toReal) := by
  rw [leadingCoefficient_two]
  have h := tendsto_pattern_count k q hq
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNp : 0 < N := by omega
  rw [moment_two_eq_card hNp hk hq (hM N hNp)]
  have hmk : k ≤ k * q := by nlinarith
  have hm : 1 ≤ k * q := by omega
  have hd : k - 1 ≤ (k * q) ^ 2 := by nlinarith [Nat.sub_le k 1]
  have he : (((k * q) ^ 2 - (k - 1) : ℕ) : ℝ) =
      ((k * q : ℕ) : ℝ) ^ 2 - (k - 1 : ℕ) := by
    rw [Nat.cast_sub hd, Nat.cast_pow]
  have hexp : -(2 / (2 : ℝ) * (k * q : ℕ) ^ 2 - (k - 1 : ℕ)) =
      -(((k * q) ^ 2 - (k - 1) : ℕ) : ℝ) := by
    rw [he]
    norm_num
  rw [hexp, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]
  simp only [div_eq_mul_inv, mul_comm]

end CBetaE.Continuous

end
