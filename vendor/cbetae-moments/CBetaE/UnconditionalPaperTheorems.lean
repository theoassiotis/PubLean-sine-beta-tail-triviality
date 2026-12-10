/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MatsumotoIdentity
public import CBetaE.Theorem11
public import CBetaE.Proposition24
public import CBetaE.BetaTwoLimit

                                                                             

                                                                           
                                                                         
                                                                 
  

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE

theorem moment_eq_paired (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ b : IPattern N k q, b.val.weight (2 / beta) :=
  moment_eq_paired_of_matsumoto N k q hb (matsumoto_identity N k q hb)

theorem proposition_2_8_unconditional (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ b : IPattern N k q, b.val.weight (2 / beta) :=
  proposition_2_8 N k q hN hk hq hb (matsumoto_identity N k q hb)

theorem proposition_2_4_unconditional (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ a : JPattern N k q, a.val.toGTPattern.weight (2 / beta) :=
  proposition_2_4 N k q hN hk hq hb (matsumoto_identity N k q hb)

namespace Continuous

                                                                             
theorem proposition_1_2_unconditional (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ)
    (hbeta : beta ∈ admissible k q) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q beta hbeta.choose)
      atTop (𝓝 (leadingCoefficient k q beta hbeta.choose).toReal) :=
  proposition_1_2 k q hk hq beta hbeta (fun N _ => matsumoto_identity N k q hbeta.choose)

theorem theorem_1_1_unconditional (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (h₂ : k = 2 → beta < 4 * (q : ℝ) ^ 2) (h₃ : 3 ≤ k → beta ≤ 2) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q beta hb) atTop (𝓝 (leadingCoefficient k q beta hb).toReal) ∧
      0 < leadingCoefficient k q beta hb ∧ leadingCoefficient k q beta hb < ⊤ :=
  theorem_1_1 k q hk hq beta hb h₂ h₃ (fun N _ => matsumoto_identity N k q hb)

theorem moment_limit_one_unconditional (q : ℕ) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (1 * q : ℕ) ^ 2 - (1 - 1 : ℕ))) *
        cbetaMoment N 1 q beta hb) atTop
      (𝓝 (∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
        Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta)))) ∧
      0 < leadingCoefficient 1 q beta hb ∧ leadingCoefficient 1 q beta hb < ⊤ :=
  moment_limit_one q hq beta hb (fun N _ => matsumoto_identity N 1 q hb)

theorem moment_limit_two_unconditional (q : ℕ) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hcrit : beta < 4 * (q : ℝ) ^ 2) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (2 * q : ℕ) ^ 2 - (2 - 1 : ℕ))) *
        cbetaMoment N 2 q beta hb) atTop (𝓝 (leadingCoefficient 2 q beta hb).toReal) ∧
      0 < leadingCoefficient 2 q beta hb ∧ leadingCoefficient 2 q beta hb < ⊤ :=
  moment_limit_two q hq beta hb hcrit (fun N _ => matsumoto_identity N 2 q hb)

theorem moment_limit_of_le_two_unconditional (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ)
    (hb : 0 < beta) (hb2 : beta ≤ 2) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q beta hb) atTop (𝓝 (leadingCoefficient k q beta hb).toReal) ∧
      0 < leadingCoefficient k q beta hb ∧ leadingCoefficient k q beta hb < ⊤ :=
  moment_limit_of_le_two k q hk hq beta hb hb2 (fun N _ => matsumoto_identity N k q hb)

theorem moment_two_eq_card_unconditional {N k q : ℕ} (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    cbetaMoment N k q 2 (by norm_num) = (Nat.card (IPattern N k q) : ℝ) :=
  moment_two_eq_card hN hk hq (matsumoto_identity N k q (by norm_num))

theorem moment_limit_beta_two_unconditional (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / (2 : ℝ) * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q 2 (by norm_num)) atTop
      (𝓝 (leadingCoefficient k q 2 (by norm_num)).toReal) :=
  moment_limit_beta_two k q hk hq (fun N _ => matsumoto_identity N k q (by norm_num))

theorem moment_eq_grid_sum_unconditional {N k q : ℕ} [NeZero N] [NeZero q]
    (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ z : GridPoint N k q, (gridIPattern hN hq z).val.weight (2 / beta) :=
  moment_eq_grid_sum hN hk hq hb (matsumoto_identity N k q hb)

end Continuous
end CBetaE

end
