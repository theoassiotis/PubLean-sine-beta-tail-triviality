module

public import SineBetaMom.SzegoTransfer
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- The minimum arc separation, with a witnessing pair so that the value is
specified without a convention on empty sets. -/
def IsMinimumArcSeparation {p : ℕ} (x : Fin p → ℝ) (d : ℝ) : Prop :=
  (∀ i l, i ≠ l → d ≤ scaledArc 1 (x i) (x l)) ∧
    ∃ i l, i ≠ l ∧ d = scaledArc 1 (x i) (x l)

theorem exists_minimumArcSeparation {p : ℕ} (hp : 2 ≤ p) (x : Fin p → ℝ) :
    ∃ d, IsMinimumArcSeparation x d := by
  let s := (Finset.univ : Finset (Fin p)).offDiag
  have hne : s.Nonempty := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ : Finset (Fin p)).card by simpa using (show 1 < p from hp))
    exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩⟩
  obtain ⟨⟨i, l⟩, himem, hmin⟩ := s.exists_min_image (fun q => scaledArc 1 (x q.1) (x q.2)) hne
  exact ⟨_, fun j k hjk => hmin (j, k) (Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩), i, l, (Finset.mem_offDiag.mp himem).2.2, rfl⟩

noncomputable abbrev szegoMomentGrowthExponent {p : ℕ} (β : ℝ) (r : Fin p → ℝ) : ℝ :=
  (∑ i, (r i) ^ (2 : ℕ)) / (2 * β)

private theorem ensembleMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (α : Ω → ℕ → ℂ) (n : ℕ) (r x : Fin p → ℝ) :
    0 ≤ szegoJointMoment P α n r x :=
  integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

/-- The real moment inequality obtained from Proposition 3.2 by integration.
The capped reciprocal equals the stated minimum when the separation is positive,
and gives the block length at coincidence. -/
def SzegoMomentBlockEstimate32 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ (p : ℕ) (r : Fin p → ℝ), 2 ≤ p → (∀ i, 0 ≤ r i) →
    ∃ K : ℝ, 0 < K ∧ ∀ (j l : ℕ), 0 < j → l ≤ j → ∀ (x : Fin p → ℝ) (d : ℝ),
      IsMinimumArcSeparation x d →
      szegoJointMoment P α (j + l) r x ≤
        Real.exp ((l : ℝ) / ((j : ℝ) + 1) * szegoMomentGrowthExponent β r +
          K / ((j : ℝ) + 1) * truncatedReciprocal l d +
          K * ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
            (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1))))) *
          szegoJointMoment P α j r x

/-- The real moment inequality obtained by integrating Proposition 3.3. -/
def SzegoMomentDyadicEstimate33 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ (p : ℕ) (r : Fin p → ℝ), 2 ≤ p → (∀ i, 0 ≤ r i) →
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ), 0 < j → ∀ (x : Fin p → ℝ) (d : ℝ),
      IsMinimumArcSeparation x d → 1 ≤ (j : ℝ) * d →
      szegoJointMoment P α (2 * j) r x ≤
        (2 : ℝ) ^ szegoMomentGrowthExponent β r *
          Real.exp (K * (Real.log (1 + (j : ℝ) * d) / ((j : ℝ) * d)) ^ (1 / 3 : ℝ)) *
          szegoJointMoment P α j r x

/-- The uniform terminal-block bound needed by the proof of Proposition 3.4. -/
def SzegoMomentShortBlock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) : Prop :=
  ∀ (p : ℕ) (r : Fin p → ℝ), 2 ≤ p → (∀ i, 0 ≤ r i) →
    ∃ K : ℝ, 0 < K ∧ ∀ j N : ℕ, 0 < j → j ≤ N → N ≤ 2 * j → ∀ x : Fin p → ℝ,
      szegoJointMoment P α N r x ≤ K * szegoJointMoment P α j r x

private theorem blockError_le_two {j l : ℕ} (hlj : l ≤ j) :
    ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
      (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1)))) ≤ 2 := by
  by_cases hl : l = 0
  · simp [hl, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  let a := (l : ℝ) / ((j : ℝ) + 1)
  let b := ((j : ℝ) + 1) / ((l : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    exact (Nat.cast_le.mpr hlj).trans (le_add_of_nonneg_right zero_le_one)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ a⁻¹ := by
    dsimp [a, b]
    rw [inv_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_right zero_le_one)
  have hlog := (Real.log_le_sub_one_of_pos hb).trans ((sub_le_self _ zero_le_one).trans hb')
  have hs : a ^ (3 / 2 : ℝ) * Real.sqrt (Real.log b) ≤ a := by
    calc
      _ ≤ a ^ (3 / 2 : ℝ) * Real.sqrt (a⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (Real.rpow_nonneg ha.le _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow ha.le, ← div_eq_mul_inv, ← Real.rpow_sub ha]
        norm_num
  change a ^ (3 / 2 : ℝ) * (1 + Real.sqrt (Real.log b)) ≤ 2
  rw [mul_add, mul_one]
  have hp := Real.rpow_le_one ha.le ha1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

/-- The short last step in §3.4 uses a uniform consequence of Proposition 3.2. -/
theorem szegoMomentShortBlock_of_blockEstimate32 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Ω → ℕ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hBlock : SzegoMomentBlockEstimate32 P α β) : SzegoMomentShortBlock P α := by
  intro p r hp hr
  obtain ⟨K, hK, hBlock⟩ := hBlock p r hp hr
  let u := szegoMomentGrowthExponent β r
  refine ⟨Real.exp (u + 3 * K), Real.exp_pos _, ?_⟩
  intro j N hj hjN hN x
  let l := N - j
  have hl : l ≤ j := by omega
  have hjoin : j + l = N := Nat.add_sub_of_le hjN
  obtain ⟨d, hd⟩ := exists_minimumArcSeparation hp x
  have hs := hBlock j l hj hl x d hd
  rw [hjoin] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (ensembleMoment_nonneg P α j r x))
  let a := (l : ℝ) / ((j : ℝ) + 1)
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    exact (Nat.cast_le.mpr hl).trans (le_add_of_nonneg_right zero_le_one)
  have hu : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (r i)) (by positivity)
  have hterm₁ : a * u ≤ u := mul_le_of_le_one_left hu ha1
  have hcut : truncatedReciprocal l d ≤ l :=
    div_le_self (Nat.cast_nonneg l) (le_max_left _ _)
  have hterm₂ : K / ((j : ℝ) + 1) * truncatedReciprocal l d ≤ K := by
    calc
      _ ≤ K / ((j : ℝ) + 1) * (l : ℝ) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = K * a := by dsimp [a]; ring
      _ ≤ K := mul_le_of_le_one_right hK.le ha1
  have hterm₃ := mul_le_mul_of_nonneg_left (blockError_le_two hl) hK.le
  rw [← mul_assoc] at hterm₃
  linarith

private theorem dyadicError_le {t : ℝ} (ht : 1 ≤ t) :
    (Real.log (1 + t) / t) ^ (1 / 3 : ℝ) ≤
      (2 : ℝ) ^ (1 / 3 : ℝ) * t ^ (-(1 / 6) : ℝ) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hp : 0 < 1 + t := by positivity
  have hs : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht'.le, Real.sqrt_nonneg t]
  have hl₀ : Real.log (1 + t) = 2 * Real.log (Real.sqrt (1 + t)) := by
    conv_lhs => rw [← Real.sq_sqrt hp.le]
    rw [Real.log_pow]
    norm_num
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  have hlog' : Real.log (1 + t) ≤ 2 * Real.sqrt t := by linarith
  have hDiv₀ : 0 ≤ Real.log (1 + t) / t :=
    div_nonneg (Real.log_nonneg (by linarith)) ht'.le
  have hpow : Real.sqrt t / t = t ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_sub ht', Real.rpow_one]
  calc
    _ ≤ (2 * Real.sqrt t / t) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hDiv₀ (div_le_div_of_nonneg_right hlog' ht'.le) (by norm_num)
    _ = _ := by
      rw [mul_div_assoc, hpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le]
      norm_num

private noncomputable def dyadicError (t : ℝ) : ℝ :=
  (Real.log (1 + t) / t) ^ (1 / 3 : ℝ)

private noncomputable def dyadicErrorTotal : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 6) : ℝ))

private theorem dyadicError_sum_le {t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    ∑ b ∈ Finset.range k, dyadicError ((2 : ℝ) ^ b * t) ≤ dyadicErrorTotal := by
  let η := (2 : ℝ) ^ (-(1 / 6) : ℝ)
  let c := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hη₀ : 0 ≤ η := Real.rpow_nonneg (by norm_num) _
  have hη₁ : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hstep (b : ℕ) : dyadicError ((2 : ℝ) ^ b * t) ≤ c * η ^ b := by
    have hb : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hbT : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ b * t :=
      le_mul_of_one_le_right (by positivity) ht
    have hmono := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hb) hbT
      (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    refine (dyadicError_le (hb.trans hbT)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have hpow : ((2 : ℝ) ^ b) ^ (-(1 / 6) : ℝ) = η ^ b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    exact hmono.trans_eq hpow
  have hsum : ∑ b ∈ Finset.range k, η ^ b ≤ 1 / (1 - η) := by
    rw [le_div_iff₀ (sub_pos.mpr hη₁), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hη₀ _)
  calc
    _ ≤ ∑ b ∈ Finset.range k, c * η ^ b := Finset.sum_le_sum fun b _ => hstep b
    _ = c * ∑ b ∈ Finset.range k, η ^ b := (Finset.mul_sum _ _ _).symm
    _ ≤ c * (1 / (1 - η)) := mul_le_mul_of_nonneg_left hsum hc
    _ = dyadicErrorTotal := by simp [dyadicErrorTotal, c, η, div_eq_mul_inv]

private theorem dyadic_moment_growth {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) {p C D μ : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hStep : ∀ j : ℕ, 0 < j → 1 ≤ (j : ℝ) * μ →
      M (2 * j) ≤ (2 : ℝ) ^ p * Real.exp (C * dyadicError ((j : ℝ) * μ)) * M j)
    (hShort : ∀ j N : ℕ, 0 < j → j ≤ N → N ≤ 2 * j → M N ≤ D * M j)
    {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) (hμ : 1 ≤ (j : ℝ) * μ) :
    M N ≤ (D * Real.exp (C * dyadicErrorTotal)) * ((N : ℝ) / j) ^ p * M j := by
  let rank (b : ℕ) : ℕ := 2 ^ b * j
  let err (k : ℕ) := ∑ b ∈ Finset.range k, dyadicError ((2 : ℝ) ^ b * ((j : ℝ) * μ))
  have hrank (b : ℕ) : 0 < rank b := Nat.mul_pos (pow_pos (by decide) _) hj
  have hnext (b : ℕ) : rank (b + 1) = 2 * rank b := by simp [rank, pow_succ', mul_assoc]
  have hcast (b : ℕ) : (rank b : ℝ) = (2 : ℝ) ^ b * (j : ℝ) := by
    dsimp [rank]
    push_cast
    rfl
  have hbase (b : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hsep (b : ℕ) : 1 ≤ (rank b : ℝ) * μ := by
    rw [hcast, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (hbase b) hμ
  have hind (b : ℕ) :
      M (rank b) ≤ ((2 : ℝ) ^ b) ^ p * Real.exp (C * err b) * M j := by
    induction b with
    | zero => simp [rank, err]
    | succ b ih =>
      have H := hStep (rank b) (hrank b) (hsep b)
      rw [← hnext, hcast, mul_assoc ((2 : ℝ) ^ b) (j : ℝ) μ] at H
      refine H.trans ((mul_le_mul_of_nonneg_left ih ?_).trans_eq ?_)
      · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_nonneg _)
      · dsimp only [err]
        rw [Finset.sum_range_succ, mul_add, Real.exp_add, pow_succ',
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (by norm_num) _)]
        ring
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjN' : (j : ℝ) ≤ N := Nat.cast_le.mpr hjN
  have hratio : 1 ≤ (N : ℝ) / j := (le_div_iff₀ hj').mpr (by simpa using hjN')
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hratio (show (1 : ℝ) < 2 by norm_num)
  have hlo : rank k ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [hcast]
    exact (le_div_iff₀ hj').mp hk₁
  have hhi : N ≤ 2 * rank k := by
    apply Nat.le_of_lt
    rw [← hnext]
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [hcast]
    exact (div_lt_iff₀ hj').mp hk₂
  have hExp : Real.exp (C * err k) ≤ Real.exp (C * dyadicErrorTotal) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dyadicError_sum_le hμ k) hC)
  have hK : ((2 : ℝ) ^ k) ^ p ≤ ((N : ℝ) / j) ^ p :=
    Real.rpow_le_rpow (by positivity) hk₁ hp
  calc
    _ ≤ D * M (rank k) := hShort _ _ (hrank k) hlo hhi
    _ ≤ D * (((2 : ℝ) ^ k) ^ p * Real.exp (C * err k) * M j) :=
      mul_le_mul_of_nonneg_left (hind k) hD
    _ ≤ D * (((N : ℝ) / j) ^ p * Real.exp (C * dyadicErrorTotal) * M j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hK hExp (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _))
        (hM j)) hD
    _ = _ := by ring

/-- The dyadic iteration of Proposition 3.4, in the unconditioned form used by
the closest-pair proof in Proposition 3.5. -/
theorem szegoMomentGrowth_of_dyadicEstimate33_shortBlock {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Ω → ℕ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hDyadic : SzegoMomentDyadicEstimate33 P α β) (hShort : SzegoMomentShortBlock P α) :
    SzegoMomentGrowth P α β := by
  intro p r hp hr
  obtain ⟨C, hC, hDyadic⟩ := hDyadic p r hp hr
  obtain ⟨D, hD, hShort⟩ := hShort p r hp hr
  refine ⟨D * Real.exp (C * dyadicErrorTotal), mul_pos hD (Real.exp_pos _), ?_⟩
  intro j N hj hjN x hx
  obtain ⟨d, hd⟩ := exists_minimumArcSeparation hp x
  have hJsep : 1 ≤ (j : ℝ) * d := by
    obtain ⟨i, l, hil, hi⟩ := hd.2
    rw [hi]
    exact hx i l hil
  have hP : 0 ≤ szegoMomentGrowthExponent β r :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (r i)) (by positivity)
  exact dyadic_moment_growth
    (fun n => ensembleMoment_nonneg P α n r x) hP hC.le hD.le
    (fun k hk h => hDyadic k hk x d hd h)
    (fun k l hk hkl hl => hShort k l hk hkl hl x) hj hjN hJsep

/-- The exact inputs for the unconditioned Proposition 3.4 growth bound. -/
theorem szegoMomentGrowth_of_blockEstimate32_dyadicEstimate33 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Ω → ℕ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hBlock : SzegoMomentBlockEstimate32 P α β) (hDyadic : SzegoMomentDyadicEstimate33 P α β) :
    SzegoMomentGrowth P α β :=
  szegoMomentGrowth_of_dyadicEstimate33_shortBlock hβ hDyadic
    (szegoMomentShortBlock_of_blockEstimate32 hβ hBlock)

end SineBetaMom

end
