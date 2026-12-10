module

public import SineBetaMom.BrownianGrowthGrid
public import SineBetaMom.BrownianGrowthMoment
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

private theorem growthGrid_dist_step (m n k : ℕ) :
    dist ((16 : ℝ≥0)^m * brownianGridPoint n (k+1)) (16^m * brownianGridPoint n k) =
      (16 : ℝ)^m * ((32 : ℝ)^n)⁻¹ := by
  change dist (((16 : ℝ≥0)^m * brownianGridPoint n (k+1) : ℝ≥0) : ℝ)
    (((16 : ℝ≥0)^m * brownianGridPoint n k : ℝ≥0) : ℝ) = _
  simp only [Real.dist_eq, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [← mul_sub, brownianGridPoint_step, abs_of_nonneg (by positivity)]

private theorem growthGrid_tail_ratio {a : ℝ} (ha : 1 < a) (m n : ℕ) :
    ((16 : ℝ)^m * ((32 : ℝ)^n)⁻¹)^2 / (((4*a)^m * (1/2 : ℝ)^n)^4) =
      ((a^4)⁻¹)^m * ((64 : ℝ)⁻¹)^n := by
  rw [mul_pow, mul_pow, pow_right_comm (16 : ℝ) m 2, pow_right_comm (4*a) m 4,
    ← inv_pow, pow_right_comm ((32 : ℝ)⁻¹) n 2, pow_right_comm (1/2 : ℝ) n 4,
    mul_div_mul_comm, ← div_pow, ← div_pow]
  have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
  have hA : (16 : ℝ)^2 / (4*a)^4 = (a^4)⁻¹ := by
    field_simp [ha0]
    ring
  rw [hA]
  norm_num

private theorem ofReal_growthGrid_tail_ratio {a : ℝ} (ha : 1 < a) (m n : ℕ) :
    ENNReal.ofReal (((a^4)⁻¹)^m * ((64 : ℝ)⁻¹)^n) =
      (ENNReal.ofReal ((a^4)⁻¹))^m * ((64 : ℝ≥0∞)⁻¹)^n := by
  have ha0 : 0 ≤ a := (zero_lt_one.trans ha).le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 64)]
  norm_num

private theorem growthGrid_count_mul (n : ℕ) :
    (32 : ℝ≥0∞)^n * ((64 : ℝ≥0∞)⁻¹)^n = ((2 : ℝ≥0∞)⁻¹)^n := by
  rw [← mul_pow]
  congr 1
  rw [show (64 : ℝ≥0∞) = 32 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem ae_brownian_dilated_grid_good {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) {a : ℝ} (ha : 1 < a) :
    ∀ᵐ p ∂μ, ∀ᶠ m : ℕ in atTop, ∀ n k : ℕ, k < 32^n →
      dist (p ((16 : ℝ≥0)^m * brownianGridPoint n (k+1)))
            (p (16^m * brownianGridPoint n k)) ≤ (4*a)^m * (1/2 : ℝ)^n := by
  have ha' : 0 < a := zero_lt_one.trans ha
  let q := ENNReal.ofReal ((a^4)⁻¹)
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (by decide : (4 : ℕ) ≠ 0)))
  let E (m n k : ℕ) := {p : OneSidedRealPath |
    (4*a)^m * (1/2 : ℝ)^n ≤
      dist (p ((16 : ℝ≥0)^m * brownianGridPoint n (k+1))) (p (16^m * brownianGridPoint n k))}
  let F (m n : ℕ) := ⋃ k ∈ Finset.range (32^n), E m n k
  let G (m : ℕ) := ⋃ n : ℕ, F m n
  have hE (m n k : ℕ) :
      μ (E m n k) ≤
        (brownianEvenMoment 2 * q^m) * ((64 : ℝ≥0∞)⁻¹)^n := by
    have h := measure_brownianIncrement_tail hW (p := 2) (by decide)
      ((16 : ℝ≥0)^m * brownianGridPoint n k)
      ((16 : ℝ≥0)^m * brownianGridPoint n (k+1))
      (ε := (4*a)^m * (1/2 : ℝ)^n) (by positivity)
    rw [growthGrid_dist_step, show 2 * 2 = (4 : ℕ) by decide, growthGrid_tail_ratio ha,
      ofReal_growthGrid_tail_ratio ha, ← mul_assoc] at h
    exact h
  have hF (m n : ℕ) :
      μ (F m n) ≤ (brownianEvenMoment 2 * q^m) * ((2 : ℝ≥0∞)⁻¹)^n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (32^n), μ (E m n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (32^n),
          (brownianEvenMoment 2 * q^m) * ((64 : ℝ≥0∞)⁻¹)^n :=
        Finset.sum_le_sum fun k _ => hE m n k
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc
          _ = (brownianEvenMoment 2 * q^m) *
              ((32 : ℝ≥0∞)^n * ((64 : ℝ≥0∞)⁻¹)^n) := by ac_rfl
          _ = _ := by rw [growthGrid_count_mul]
  have hG (m : ℕ) : μ (G m) ≤ (2 * brownianEvenMoment 2) * q^m := by
    calc
      _ ≤ ∑' n, μ (F m n) := measure_iUnion_le _
      _ ≤ ∑' n, (brownianEvenMoment 2 * q^m) * ((2 : ℝ≥0∞)⁻¹)^n :=
        ENNReal.tsum_le_tsum (hF m)
      _ = (2 * brownianEvenMoment 2) * q^m := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        ac_rfl
  have hSum : (∑' m, μ (G m)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hG)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (brownianEvenMoment_ne_top 2))
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')
  filter_upwards [ae_eventually_notMem hSum] with p hp
  filter_upwards [hp] with m hm
  intro n k hk
  exact le_of_not_ge fun h => hm
    (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, h⟩⟩)

private theorem ae_brownian_eventual_sup_bound {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) {a : ℝ} (ha : 1 < a) :
    ∀ᵐ p ∂μ, ∀ᶠ m : ℕ in atTop, ∀ t : ℝ≥0, t ≤ (16 : ℝ≥0)^m →
      dist (p t) (p 0) ≤ 33 * (4*a)^m := by
  filter_upwards [ae_brownian_dilated_grid_good hW ha] with p hp
  filter_upwards [hp] with m hm
  intro t ht
  have ha' : 0 < a := zero_lt_one.trans ha
  let L : ℝ≥0 := (16 : ℝ≥0)^m
  let f (u : ℝ≥0) := p (L*u)
  have hL : 0 < L := by positivity
  have hf : Continuous f := p.continuous.comp (continuous_const.mul continuous_id)
  have ht' : t / L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using ht)
  have hT := brownianGrid_unit_sup_bound hf (by positivity : 0 ≤ (4*a)^m) hm ht'
  have hEq : L * (t / L) = t := by rw [mul_comm, div_mul_cancel₀ _ hL.ne']
  simpa only [f, hEq, mul_zero] using hT


/-- Brownian sample paths have global growth bounded by every power strictly
above one half, with a path-dependent finite constant. -/
theorem ae_oneSidedBrownian_polynomial_growth {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂μ, ∃ K ≥ (1 : ℝ), ∀ t : ℝ≥0,
      |p t| ≤ K * (1 + (t : ℝ)^(1/2+ε)) := by
  let a := (16 : ℝ)^ε
  let b := 1/2+ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hε
  have hb : 0 ≤ b := by unfold b; positivity
  have hBase : 4*a = (16 : ℝ)^b := by
    unfold a b
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 16), ← Real.sqrt_eq_rpow]
    have h : Real.sqrt (16 : ℝ) = 4 := by
      convert Real.sqrt_sq (show (0:ℝ) ≤ 4 by norm_num) using 2
      norm_num
    rw [h]
  filter_upwards [hW.eval_zero_ae_eq_zero, ae_brownian_eventual_sup_bound hW ha] with p h0 hp
  obtain ⟨m, hm⟩ := eventually_atTop.mp hp
  let L : ℝ≥0 := (16 : ℝ≥0)^m
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let K := max 1 (max M (33*(4*a)))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,fun t => ?_⟩
  have hPos : 0 ≤ (t : ℝ)^b := Real.rpow_nonneg t.coe_nonneg _
  by_cases ht : t ≤ L
  · calc
      _ ≤ M := by simpa only [Real.norm_eq_abs] using hM t ⟨zero_le,ht⟩
      _ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hK) (le_add_of_nonneg_right hPos)
  have hOne : (1 : ℝ≥0) ≤ t := (one_le_pow₀ (by norm_num)).trans (le_of_not_ge ht)
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near hOne (by norm_num : (1 : ℝ≥0) < 16)
  have hn : m ≤ n := by
    by_contra! h
    have hPow : (16 : ℝ≥0)^(n+1) ≤ 16^m := pow_right_mono₀ (by norm_num) (by omega)
    exact (lt_of_not_ge ht).not_ge (hn₂.le.trans hPow)
  have hB := hm (n+1) (hn.trans (Nat.le_succ _)) t hn₂.le
  rw [Real.dist_eq,h0,sub_zero] at hB
  have hT : (16 : ℝ)^n ≤ (t : ℝ) := by exact_mod_cast hn₁
  have hR : (4*a)^n ≤ (t : ℝ)^b := by
    rw [hBase, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 16), mul_comm b,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)]
    exact Real.rpow_le_rpow (by positivity) hT hb
  have hK' : 33*(4*a) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have ha0 : 0 ≤ a := zero_le_one.trans ha.le
  calc
    _ ≤ 33*(4*a)^(n+1) := hB
    _ = (33*(4*a))*(4*a)^n := by rw [pow_succ]; ring
    _ ≤ K*(t : ℝ)^b := mul_le_mul hK' hR (by positivity) (zero_le_one.trans hK)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hK)

end SineBetaMom

end
