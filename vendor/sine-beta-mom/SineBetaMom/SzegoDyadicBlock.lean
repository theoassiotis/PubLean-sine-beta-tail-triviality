module

public import SineBetaMom.SzegoGrowth
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SineBetaMom

private def blockRank (j q b : ℕ) : ℕ :=
  j + b * (j / q) + min b (j % q)

private def blockLength (j q b : ℕ) : ℕ :=
  j / q + if b < j % q then 1 else 0

private theorem blockRank_zero (j q : ℕ) : blockRank j q 0 = j := by
  simp [blockRank]

private theorem blockRank_succ (j q b : ℕ) :
    blockRank j q (b + 1) = blockRank j q b + blockLength j q b := by
  unfold blockRank blockLength
  rw [Nat.succ_mul]
  by_cases hb : b < j % q
  · rw [ite_eq_left hb, min_eq_left hb.le, min_eq_left (by omega : b + 1 ≤ j % q)]
    omega
  · rw [ite_eq_right hb, min_eq_right (by omega : j % q ≤ b),
      min_eq_right (by omega : j % q ≤ b + 1)]
    omega

private theorem blockRank_end {j q : ℕ} (hq : 0 < q) : blockRank j q q = 2 * j := by
  rw [blockRank, min_eq_right (Nat.mod_lt j hq).le]
  have hdiv := Nat.div_add_mod j q
  omega

private theorem blockRank_mono (j q : ℕ) : Monotone (blockRank j q) := by
  intro b c hbc
  unfold blockRank
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _) (min_le_min hbc le_rfl)

private theorem le_blockRank (j q b : ℕ) : j ≤ blockRank j q b := by
  unfold blockRank
  omega

private theorem blockRank_le_double {j q b : ℕ} (hq : 0 < q) (hb : b ≤ q) :
    blockRank j q b ≤ 2 * j :=
  (blockRank_mono j q hb).trans_eq (blockRank_end hq)

private theorem blockLength_le_rank {j q b : ℕ} (hq : 0 < q) (hb : b < q) :
    blockLength j q b ≤ blockRank j q b := by
  have hnext := blockRank_le_double (j := j) hq (show b + 1 ≤ q from hb)
  rw [blockRank_succ] at hnext
  have hprev := le_blockRank j q b
  omega

private theorem blockLength_real_bounds {j q : ℕ} (hq : 0 < q) (b : ℕ) :
    (j : ℝ) / q ≤ (blockLength j q b : ℝ) + 1 ∧
      (blockLength j q b : ℝ) ≤ (j : ℝ) / q + 1 := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqLo : (j / q : ℕ) ≤ blockLength j q b := by unfold blockLength; omega
  have hqHi : blockLength j q b ≤ j / q + 1 := by unfold blockLength; split <;> omega
  have hfloor : ((j / q : ℕ) : ℝ) ≤ (j : ℝ) / q :=
    (le_div_iff₀ hq').mpr (by exact_mod_cast Nat.div_mul_le_self j q)
  have hceilNat : j < (j / q + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hceil : (j : ℝ) / q ≤ ((j / q : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ hq').mpr (by exact_mod_cast hceilNat.le)
  have hqLo' : ((j / q : ℕ) : ℝ) ≤ blockLength j q b := Nat.cast_le.mpr hqLo
  have hqHi' : (blockLength j q b : ℝ) ≤ ((j / q : ℕ) : ℝ) + 1 := by exact_mod_cast hqHi
  exact ⟨hceil.trans (add_le_add hqLo' le_rfl), hqHi'.trans (add_le_add hfloor le_rfl)⟩

private theorem blockRatios {j q b : ℕ} (hq : 0 < q) (hqj : q ≤ j) (hb : b < q) :
    (blockLength j q b : ℝ) / (blockRank j q b : ℝ) ≤ 2 / (q : ℝ) ∧
      ((blockRank j q b : ℝ) + 1) / ((blockLength j q b : ℝ) + 1) ≤ 3 * (q : ℝ) := by
  let l := blockLength j q b
  let k := blockRank j q b
  have hj : 0 < j := hq.trans_le hqj
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (hj.trans_le (le_blockRank j q b))
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjk : (j : ℝ) ≤ k := Nat.cast_le.mpr (le_blockRank j q b)
  obtain ⟨hLenLower, hLenUpper⟩ := blockLength_real_bounds (j := j) hq b
  change (l : ℝ) / k ≤ 2 / (q : ℝ) ∧ ((k : ℝ) + 1) / ((l : ℝ) + 1) ≤ 3 * (q : ℝ)
  have hjq : (1 : ℝ) ≤ (j : ℝ) / q := (one_le_div hq').mpr (Nat.cast_le.mpr hqj)
  change (j : ℝ) / q ≤ (l : ℝ) + 1 at hLenLower
  change (l : ℝ) ≤ (j : ℝ) / q + 1 at hLenUpper
  constructor
  · apply (div_le_iff₀ hk).mpr
    calc
      (l : ℝ) ≤ (j : ℝ) / q + 1 := hLenUpper
      _ ≤ 2 * ((j : ℝ) / q) := by linarith
      _ = 2 / (q : ℝ) * j := by ring
      _ ≤ 2 / (q : ℝ) * k := mul_le_mul_of_nonneg_left hjk (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < (l : ℝ) + 1)).mpr
    have hkUpper : (k : ℝ) ≤ 2 * (j : ℝ) := by
      exact_mod_cast blockRank_le_double hq hb.le
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hLen := (div_le_iff₀ hq').mp hLenLower
    nlinarith

private theorem sub_log_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ (2 : ℕ) := by
  have hpos : 0 < 1 + x := by positivity
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hpos.ne']
    ring
  rw [hfrac] at hinv
  have hSq : x - x ^ (2 : ℕ) ≤ x / (1 + x) := by
    rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg x) hx]
  linarith

private noncomputable def blockFluctuationConstant : ℝ :=
  (2 : ℝ) ^ (3 / 2 : ℝ) * ((Real.sqrt (Real.log 2))⁻¹ + Real.sqrt 2)

private theorem blockFluctuationConstant_pos : 0 < blockFluctuationConstant := by
  unfold blockFluctuationConstant
  have h : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  positivity

private theorem blockFluctuation_bound {q : ℕ} (hq : 0 < q) {a b : ℝ}
    (ha : 0 ≤ a) (haq : a ≤ 2 / (q : ℝ)) (hb : 0 < b) (hbq : b ≤ 3 * (q : ℝ)) :
    a ^ (3 / 2 : ℝ) * (1 + Real.sqrt (Real.log b)) ≤
      blockFluctuationConstant * (q : ℝ) ^ (-(3 / 2) : ℝ) *
        Real.sqrt (Real.log (1 + (q : ℝ))) := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let t := Real.log (1 + (q : ℝ))
  let s := Real.sqrt (Real.log 2)
  have hs : 0 < s := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hsT : s ≤ Real.sqrt t := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have hlog : Real.log b ≤ 2 * t := by
    have hb₂ : b ≤ (1 + (q : ℝ)) ^ (2 : ℕ) := hbq.trans (by nlinarith [sq_nonneg ((q : ℝ) - 1)])
    have h := Real.log_le_log hb hb₂
    rw [Real.log_pow] at h
    exact h
  have hOne : 1 ≤ s⁻¹ * Real.sqrt t := by
    rw [inv_mul_eq_div, one_le_div hs]
    exact hsT
  have hRoot : Real.sqrt (Real.log b) ≤ Real.sqrt 2 * Real.sqrt t :=
    (Real.sqrt_le_sqrt hlog).trans_eq (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t)
  have haPow : a ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ) := by
    refine (Real.rpow_le_rpow ha haq (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hq'.le, Real.rpow_neg hq'.le, div_eq_mul_inv]
  calc
    _ ≤ ((2 : ℝ) ^ (3 / 2 : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ)) *
        (s⁻¹ * Real.sqrt t + Real.sqrt 2 * Real.sqrt t) :=
      mul_le_mul haPow (add_le_add hOne hRoot) (by positivity) (by positivity)
    _ = _ := by dsimp [blockFluctuationConstant, s, t]; ring

private noncomputable def blockExponent (u K d : ℝ) (k l : ℕ) : ℝ :=
  (l : ℝ) / ((k : ℝ) + 1) * u +
    K / ((k : ℝ) + 1) * truncatedReciprocal l d +
    K * ((l : ℝ) / ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) *
      (1 + Real.sqrt (Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1))))

private noncomputable def blockRate (u K d : ℝ) (j q : ℕ) : ℝ :=
  4 * u / (q : ℝ) ^ (2 : ℕ) + K / ((j : ℝ) * d) +
    K * blockFluctuationConstant * (q : ℝ) ^ (-(3 / 2) : ℝ) *
      Real.sqrt (Real.log (1 + (q : ℝ)))

private theorem blockExponent_le {j q b : ℕ} (hq : 0 < q) (hqj : q ≤ j) (hb : b < q)
    {u K d : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (hd : 0 < d) :
    blockExponent u K d (blockRank j q b) (blockLength j q b) ≤
      u * Real.log ((blockRank j q (b + 1) : ℝ) / (blockRank j q b : ℝ)) +
        blockRate u K d j q := by
  let k := blockRank j q b
  let l := blockLength j q b
  let a := (l : ℝ) / k
  let a' := (l : ℝ) / ((k : ℝ) + 1)
  let c := ((k : ℝ) + 1) / ((l : ℝ) + 1)
  let R := (blockRank j q (b + 1) : ℝ) / (k : ℝ)
  have hj : 0 < j := hq.trans_le hqj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (hj.trans_le (le_blockRank j q b))
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hJk : (j : ℝ) ≤ k := Nat.cast_le.mpr (le_blockRank j q b)
  obtain ⟨haq, hcq⟩ := blockRatios hq hqj hb
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hk.le
  have ha' : 0 ≤ a' := by dsimp [a']; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have haLe : a' ≤ a :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk (le_add_of_nonneg_right zero_le_one)
  have hcEq : R = 1 + a := by
    dsimp [R, a, k, l]
    rw [blockRank_succ, Nat.cast_add, add_div, div_self hk.ne']
  have hsq : a ^ (2 : ℕ) ≤ (2 / (q : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ ha haq _
  have hdiag : a' * u ≤ u * Real.log R + 4 * u / (q : ℝ) ^ (2 : ℕ) := by
    have h := sub_log_one_add_le_sq ha
    rw [← hcEq] at h
    have htotal : a' ≤ Real.log R + (2 / (q : ℝ)) ^ (2 : ℕ) := by linarith
    calc
      _ ≤ (Real.log R + (2 / (q : ℝ)) ^ (2 : ℕ)) * u :=
        mul_le_mul_of_nonneg_right htotal hu
      _ = _ := by rw [div_pow]; ring
  have hcutoff : truncatedReciprocal l d ≤ d⁻¹ := by
    by_cases hl : 0 < l
    · rw [truncatedReciprocal_eq_min hl hd]
      exact min_le_right _ _
    · have hzero : l = 0 := by omega
      simp [hzero, truncatedReciprocal, inv_nonneg.mpr hd.le]
  have hpair : K / ((k : ℝ) + 1) * truncatedReciprocal l d ≤ K / ((j : ℝ) * d) := by
    calc
      _ ≤ K / ((k : ℝ) + 1) * d⁻¹ :=
        mul_le_mul_of_nonneg_left hcutoff (by positivity)
      _ ≤ K / (j : ℝ) * d⁻¹ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hK hj' (hJk.trans (le_add_of_nonneg_right zero_le_one)))
          (inv_nonneg.mpr hd.le)
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hfluct := mul_le_mul_of_nonneg_left (blockFluctuation_bound hq ha' (haLe.trans haq) hc hcq) hK
  change a' * u + K / ((k : ℝ) + 1) * truncatedReciprocal l d +
      K * a' ^ (3 / 2 : ℝ) * (1 + Real.sqrt (Real.log c)) ≤
    u * Real.log R + blockRate u K d j q
  unfold blockRate
  simp only [← mul_assoc] at hfluct
  linarith

private theorem blockRate_mul_rank {j q : ℕ} (hq : 0 < q) {u K d : ℝ} :
    (q : ℝ) * blockRate u K d j q =
      4 * u / (q : ℝ) + K * ((q : ℝ) / ((j : ℝ) * d)) +
        K * blockFluctuationConstant *
          Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)) := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog : 0 ≤ Real.log (1 + (q : ℝ)) := Real.log_nonneg (by linarith)
  have hSqrt :
      (q : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ) * Real.sqrt (Real.log (1 + (q : ℝ))) =
        Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)) := by
    have hpow : (q : ℝ) * (q : ℝ) ^ (-(3 / 2) : ℝ) =
        ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq',
        show (1 + -(3 / 2) : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hq'.le]
    rw [Real.sqrt_div hlog, hpow, Real.sqrt_eq_rpow (q : ℝ), inv_mul_eq_div]
  unfold blockRate
  rw [mul_add, mul_add]
  have hDiag : (q : ℝ) * (4 * u / (q : ℝ) ^ (2 : ℕ)) = 4 * u / (q : ℝ) := by
    field_simp
  rw [hDiag, ← hSqrt]
  ring

private theorem dyadic_from_balanced_blocks {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k)
    {j q : ℕ} (hq : 0 < q) (hqj : q ≤ j) {u K d : ℝ}
    (hu : 0 ≤ u) (hK : 0 ≤ K) (hd : 0 < d)
    (hBlock : ∀ k l : ℕ, 0 < k → l ≤ k →
      M (k + l) ≤ Real.exp (blockExponent u K d k l) * M k) :
    M (2 * j) ≤
      Real.exp (u * Real.log 2 + (4 * u / (q : ℝ) + K * ((q : ℝ) / ((j : ℝ) * d)) +
        K * blockFluctuationConstant * Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)))) * M j := by
  let B := blockRate u K d j q
  let F (b : ℕ) := Real.log ((blockRank j q b : ℝ) / (j : ℝ))
  have hj : 0 < j := hq.trans_le hqj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hRank (b : ℕ) : 0 < blockRank j q b := hj.trans_le (le_blockRank j q b)
  have hRank' (b : ℕ) : 0 < (blockRank j q b : ℝ) := Nat.cast_pos.mpr (hRank b)
  have hLog (b : ℕ) :
      Real.log ((blockRank j q (b + 1) : ℝ) / (blockRank j q b : ℝ)) + F b = F (b + 1) := by
    dsimp [F]
    rw [← Real.log_mul (div_ne_zero (hRank' _).ne' (hRank' _).ne')
      (div_ne_zero (hRank' _).ne' hj'.ne')]
    congr 1
    field_simp [(hRank' b).ne', hj'.ne']
  have hInd (b : ℕ) (hb : b ≤ q) :
      M (blockRank j q b) ≤ Real.exp (u * F b + (b : ℝ) * B) * M j := by
    induction b with
    | zero => simp [blockRank_zero, F, hj'.ne']
    | succ b ih =>
      have hb' : b < q := hb
      let k := blockRank j q b
      let l := blockLength j q b
      let R := Real.log ((blockRank j q (b + 1) : ℝ) / (k : ℝ))
      have hStep : M (blockRank j q (b + 1)) ≤ Real.exp (u * R + B) * M k := by
        rw [blockRank_succ]
        refine (hBlock k l (hRank b) (blockLength_le_rank hq hb')).trans ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (blockExponent_le hq hqj hb' hu hK hd))
          (hM k)
      calc
        _ ≤ Real.exp (u * R + B) * M k := hStep
        _ ≤ Real.exp (u * R + B) * (Real.exp (u * F b + (b : ℝ) * B) * M j) :=
          mul_le_mul_of_nonneg_left (ih hb'.le) (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          have hFr : R + F b = F (b + 1) := hLog b
          congr 2
          rw [Nat.cast_succ, ← hFr]
          ring
  have hFin : F q = Real.log 2 := by
    dsimp [F]
    rw [blockRank_end hq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hj'.ne']
  have h := hInd q le_rfl
  rw [blockRank_end hq, hFin] at h
  dsimp only [B] at h
  rw [blockRate_mul_rank hq] at h
  exact h

private noncomputable def dyadicScaleError (t : ℝ) : ℝ :=
  (Real.log (1 + t) / t) ^ (1 / 3 : ℝ)

/-- Choose the number of balanced blocks at the scale in the proof of Proposition 3.3. -/
private theorem exists_optimized_block_count :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : ℕ) (t : ℝ), 0 < j → 1 ≤ t → t ≤ 4 * (j : ℝ) →
        ∃ q : ℕ, 0 < q ∧ q ≤ j ∧
          (q : ℝ)⁻¹ ≤ C * dyadicScaleError t ∧
          (q : ℝ) / t ≤ C * dyadicScaleError t ∧
          Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)) ≤ C * dyadicScaleError t := by
  let L₀ := Real.log 2
  let C₁ := 4 / L₀ ^ (2 / 3 : ℝ)
  let C₂ := 1 + (L₀ ^ (1 / 3 : ℝ))⁻¹
  let C₃ := Real.sqrt 8
  let C := max C₁ (max C₂ C₃)
  have hL₀ : 0 < L₀ := Real.log_pos (by norm_num)
  have hC₁ : 0 < C₁ := div_pos (by norm_num) (Real.rpow_pos_of_pos hL₀ _)
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro j t hj ht htj
  let L := Real.log (1 + t)
  let w := t ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)
  let e := dyadicScaleError t
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hLLo : L₀ ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL : 0 < L := hL₀.trans_le hLLo
  have hfrac : 0 ≤ L / t := div_nonneg hL.le ht'.le
  have hLHi : L ≤ t := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos ht' _) (Real.rpow_pos_of_pos hL _)
  have he : 0 < e := Real.rpow_pos_of_pos (div_pos hL ht') _
  have hwHi : w ≤ t := by
    calc
      _ ≤ t ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLHi (by norm_num))
          (Real.rpow_nonneg ht'.le _)
      _ = _ := by rw [← Real.rpow_add ht', show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hwLo : L₀ ^ (1 / 3 : ℝ) ≤ w := by
    apply le_trans (Real.rpow_le_rpow hL₀.le hLLo (by norm_num))
    exact le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) (Real.one_le_rpow ht (by norm_num))
  let q := min j ⌈w⌉₊
  have hq : 0 < q := lt_min hj (Nat.ceil_pos.mpr hw)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqj : q ≤ j := min_le_left _ _
  have hqHi : (q : ℝ) ≤ w + 1 :=
    (Nat.cast_le.mpr (min_le_right j ⌈w⌉₊)).trans (Nat.ceil_lt_add_one hw.le).le
  have hqLo : w / 4 ≤ (q : ℝ) := by
    have hCast : (q : ℝ) = min (j : ℝ) (⌈w⌉₊ : ℝ) := Nat.cast_min _ _
    rw [hCast]
    refine le_min ?_ ((div_le_self hw.le (by norm_num)).trans (Nat.le_ceil w))
    linarith [hwHi.trans htj]
  have hqHi' : (q : ℝ) ≤ 2 * t := by linarith
  have hqInv : (q : ℝ)⁻¹ ≤ 4 / w := by
    rw [inv_eq_one_div, div_le_div_iff₀ hq' hw, one_mul]
    linarith
  have heEq : e = L ^ (1 / 3 : ℝ) / t ^ (1 / 3 : ℝ) :=
    Real.div_rpow hL.le ht'.le _
  have hWe : w = t * e := by
    rw [heEq, ← mul_div_assoc]
    apply (eq_div_iff (Real.rpow_pos_of_pos ht' (1 / 3)).ne').2
    dsimp [w]
    calc
      _ = (t ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) * L ^ (1 / 3 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add ht', show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hWeDiv : w / t = e := by
    rw [hWe, mul_comm t, mul_div_cancel_right₀ _ ht'.ne']
  have hEw : w * e = t ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
    rw [heEq]
    calc
      _ = (t ^ (2 / 3 : ℝ) / t ^ (1 / 3 : ℝ)) *
          (L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) := by dsimp [w]; ring
      _ = _ := by
        rw [← Real.rpow_sub ht', ← Real.rpow_add hL]
        norm_num
  have hEwLo : L₀ ^ (2 / 3 : ℝ) ≤ w * e := by
    rw [hEw]
    exact (Real.rpow_le_rpow hL₀.le hLLo (by norm_num)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) (Real.one_le_rpow ht (by norm_num)))
  have hInv : 4 / w ≤ C₁ * e := by
    rw [div_le_iff₀ hw]
    calc
      (4 : ℝ) = C₁ * L₀ ^ (2 / 3 : ℝ) := by
        dsimp [C₁]
        exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL₀ (2 / 3)).ne').symm
      _ ≤ C₁ * (w * e) := mul_le_mul_of_nonneg_left hEwLo hC₁.le
      _ = _ := by ring
  have hDiv : (q : ℝ) / t ≤ C₂ * e := by
    have hsmall : 1 ≤ (L₀ ^ (1 / 3 : ℝ))⁻¹ * w := by
      rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hL₀ _)]
      exact hwLo
    have hW : w + 1 ≤ C₂ * w := by
      dsimp [C₂]
      rw [add_mul, one_mul]
      exact add_le_add le_rfl hsmall
    exact (div_le_div_of_nonneg_right (hqHi.trans hW) ht'.le).trans_eq
      (by rw [mul_div_assoc, hWeDiv])
  have hRoot : Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)) ≤ C₃ * e := by
    have hLogQ : Real.log (1 + (q : ℝ)) ≤ 2 * L := by
      have hArg : 1 + (q : ℝ) ≤ (1 + t) ^ (2 : ℕ) := by nlinarith [sq_nonneg t]
      have h := Real.log_le_log (by positivity : 0 < 1 + (q : ℝ)) hArg
      rw [Real.log_pow] at h
      exact h
    have hRat : Real.log (1 + (q : ℝ)) / (q : ℝ) ≤ 8 * (L / w) := by
      calc
        _ ≤ 2 * L / (q : ℝ) := div_le_div_of_nonneg_right hLogQ hq'.le
        _ = (2 * L) * (q : ℝ)⁻¹ := div_eq_mul_inv ..
        _ ≤ (2 * L) * (4 / w) := mul_le_mul_of_nonneg_left hqInv (by positivity)
        _ = _ := by ring
    have hCube : e ^ (3 : ℕ) = L / t := by
      change ((L / t) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = L / t
      rw [← Real.rpow_mul_natCast hfrac]
      norm_num
    have hLw : L / w = e ^ (2 : ℕ) := by
      apply (div_eq_iff hw.ne').mpr
      rw [hWe]
      calc
        _ = t * (L / t) := by field_simp
        _ = t * e ^ (3 : ℕ) := by rw [hCube]
        _ = _ := by ring
    exact (Real.sqrt_le_sqrt hRat).trans_eq (by
      rw [hLw, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_sq he.le])
  have hC₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨q, hq, hqj,
    (hqInv.trans hInv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le),
    hDiv.trans (mul_le_mul_of_nonneg_right hC₂ he.le),
    hRoot.trans (mul_le_mul_of_nonneg_right hC₃ he.le)⟩

/-- The balanced short-block argument of Proposition 3.3, with the source's
logarithmic dyadic error and the explicit Proposition 3.2 input. -/
theorem szegoMomentDyadicEstimate33_of_blockEstimate32 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Ω → ℕ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hBlock : SzegoMomentBlockEstimate32 P α β) : SzegoMomentDyadicEstimate33 P α β := by
  intro p r hp hr
  obtain ⟨K, hK, hBlock⟩ := hBlock p r hp hr
  obtain ⟨C, hC, hCount⟩ := exists_optimized_block_count
  let u := szegoMomentGrowthExponent β r
  let K' := (4 * u + K + K * blockFluctuationConstant) * C
  have hu : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (r i)) (by positivity)
  have hF := blockFluctuationConstant_pos
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨K', hK', ?_⟩
  intro j hj x d hd hsep
  let t := (j : ℝ) * d
  let M n := szegoJointMoment P α n r x
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hd' : 0 < d := pos_of_mul_pos_right (zero_lt_one.trans_le hsep) hj'.le
  have hdHi : d ≤ 4 := by
    obtain ⟨i, l, hil, hi⟩ := hd.2
    rw [hi]
    have hh := scaledArc_le_half_period 1 (x i) (x l)
    simp only [Nat.cast_one, mul_one] at hh
    exact hh.trans Real.pi_lt_four.le
  have htHi : t ≤ 4 * (j : ℝ) := by
    change (j : ℝ) * d ≤ _
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left hdHi hj'.le
  obtain ⟨q, hq, hqj, hqInv, hqDiv, hqSqrt⟩ := hCount j t hj hsep htHi
  have hM (n : ℕ) : 0 ≤ M n :=
    integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have h := dyadic_from_balanced_blocks hM hq hqj hu hK.le hd'
    (fun k l hk hl => hBlock k l hk hl x d hd)
  have hDiag : 4 * u / (q : ℝ) ≤ 4 * u * (C * dyadicScaleError t) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hqInv (by positivity)
  have hCross := mul_le_mul_of_nonneg_left hqDiv hK.le
  have hFluct := mul_le_mul_of_nonneg_left hqSqrt (mul_nonneg hK.le hF.le)
  have hError : 4 * u / (q : ℝ) + K * ((q : ℝ) / ((j : ℝ) * d)) +
      K * blockFluctuationConstant * Real.sqrt (Real.log (1 + (q : ℝ)) / (q : ℝ)) ≤
        K' * dyadicScaleError t := by
    refine (add_le_add (add_le_add hDiag hCross) hFluct).trans_eq ?_
    dsimp [K']
    ring
  have hFinal := h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (add_le_add le_rfl hError)) (hM j))
  rw [Real.exp_add, mul_comm u, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hFinal
  exact hFinal

/-- Proposition 3.4 follows from Proposition 3.2 through the checked
balanced-block estimate in Proposition 3.3. -/
theorem szegoMomentGrowth_of_blockEstimate32 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Ω → ℕ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hBlock : SzegoMomentBlockEstimate32 P α β) : SzegoMomentGrowth P α β :=
  szegoMomentGrowth_of_blockEstimate32_dyadicEstimate33 hβ hBlock
    (szegoMomentDyadicEstimate33_of_blockEstimate32 hβ hBlock)

/-- Proposition 3.5 follows from the block estimate in Proposition 3.2 and
the one-point seed. -/
theorem szegoSharpMomentEstimate_of_seed_blockEstimate32 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Ω → ℕ → ℂ} (hα : Measurable α)
    (hαbound : ∀ᵐ ω ∂P, ∀ n, ‖α ω n‖ ≤ 1) {β : ℝ} (hβ : 0 < β)
    (hSeed : SzegoMomentSeed P α β) (hBlock : SzegoMomentBlockEstimate32 P α β) :
    SzegoSharpMomentEstimate P α β :=
  szegoSharpMomentEstimate_of_seed_growth hα hαbound hβ hSeed
    (szegoMomentGrowth_of_blockEstimate32 hβ hBlock)

end SineBetaMom

end
