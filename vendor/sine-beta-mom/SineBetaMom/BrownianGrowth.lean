module

public import SineBetaMom.BrownianGrowthGrid
public import SineBetaMom.BrownianGrowthMoment
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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

private theorem growthGrid_tail_ratio (m n : ℕ) :
    ((16 : ℝ)^m * ((32 : ℝ)^n)⁻¹)^2 / (((8 : ℝ)^m * (1/2 : ℝ)^n)^4) =
      ((16 : ℝ)⁻¹)^m * ((64 : ℝ)⁻¹)^n := by
  rw [mul_pow, mul_pow, pow_right_comm (16 : ℝ) m 2, pow_right_comm (8 : ℝ) m 4,
    ← inv_pow, pow_right_comm ((32 : ℝ)⁻¹) n 2, pow_right_comm (1/2 : ℝ) n 4,
    mul_div_mul_comm, ← div_pow, ← div_pow]
  norm_num

private theorem ofReal_growthGrid_tail_ratio (m n : ℕ) :
    ENNReal.ofReal (((16 : ℝ)⁻¹)^m * ((64 : ℝ)⁻¹)^n) =
      ((16 : ℝ≥0∞)⁻¹)^m * ((64 : ℝ≥0∞)⁻¹)^n := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 16),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 64)]
  norm_num

private theorem growthGrid_count_mul (n : ℕ) :
    (32 : ℝ≥0∞)^n * ((64 : ℝ≥0∞)⁻¹)^n = ((2 : ℝ≥0∞)⁻¹)^n := by
  rw [← mul_pow]
  congr 1
  rw [show (64 : ℝ≥0∞) = 32 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem ae_brownian_dilated_grid_good {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ∀ᵐ p ∂μ, ∀ᶠ m : ℕ in atTop, ∀ n k : ℕ, k < 32^n →
      dist (p ((16 : ℝ≥0)^m * brownianGridPoint n (k+1)))
            (p (16^m * brownianGridPoint n k)) ≤ (8 : ℝ)^m * (1/2 : ℝ)^n := by
  let E (m n k : ℕ) := {p : OneSidedRealPath |
    (8 : ℝ)^m * (1/2 : ℝ)^n ≤
      dist (p ((16 : ℝ≥0)^m * brownianGridPoint n (k+1))) (p (16^m * brownianGridPoint n k))}
  let F (m n : ℕ) := ⋃ k ∈ Finset.range (32^n), E m n k
  let G (m : ℕ) := ⋃ n : ℕ, F m n
  have hE (m n k : ℕ) :
      μ (E m n k) ≤
        (brownianEvenMoment 2 * ((16 : ℝ≥0∞)⁻¹)^m) * ((64 : ℝ≥0∞)⁻¹)^n := by
    have h := measure_brownianIncrement_tail hW (p := 2) (by decide)
      ((16 : ℝ≥0)^m * brownianGridPoint n k)
      ((16 : ℝ≥0)^m * brownianGridPoint n (k+1))
      (ε := (8 : ℝ)^m * (1/2 : ℝ)^n) (by positivity)
    rw [growthGrid_dist_step, show 2 * 2 = (4 : ℕ) by decide, growthGrid_tail_ratio,
      ofReal_growthGrid_tail_ratio, ← mul_assoc] at h
    exact h
  have hF (m n : ℕ) :
      μ (F m n) ≤ (brownianEvenMoment 2 * ((16 : ℝ≥0∞)⁻¹)^m) * ((2 : ℝ≥0∞)⁻¹)^n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (32^n), μ (E m n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (32^n),
          (brownianEvenMoment 2 * ((16 : ℝ≥0∞)⁻¹)^m) * ((64 : ℝ≥0∞)⁻¹)^n :=
        Finset.sum_le_sum fun k _ => hE m n k
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc
          _ = (brownianEvenMoment 2 * ((16 : ℝ≥0∞)⁻¹)^m) *
              ((32 : ℝ≥0∞)^n * ((64 : ℝ≥0∞)⁻¹)^n) := by ac_rfl
          _ = _ := by rw [growthGrid_count_mul]
  have hG (m : ℕ) : μ (G m) ≤ (2 * brownianEvenMoment 2) * ((2 : ℝ≥0∞)⁻¹)^m := by
    calc
      _ ≤ ∑' n, μ (F m n) := measure_iUnion_le _
      _ ≤ ∑' n, (brownianEvenMoment 2 * ((16 : ℝ≥0∞)⁻¹)^m) * ((2 : ℝ≥0∞)⁻¹)^n :=
        ENNReal.tsum_le_tsum (hF m)
      _ = (2 * brownianEvenMoment 2) * ((16 : ℝ≥0∞)⁻¹)^m := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        ac_rfl
      _ ≤ _ := mul_le_mul_right (pow_le_pow_left'
        (show (16 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ from ENNReal.inv_le_inv.mpr (by norm_num)) m) _
  have hSum : (∑' m, μ (G m)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hG)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (brownianEvenMoment_ne_top 2))
      (by norm_num)
  filter_upwards [ae_eventually_notMem hSum] with p hp
  filter_upwards [hp] with m hm
  intro n k hk
  exact le_of_not_ge fun h => hm
    (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, h⟩⟩)

private theorem ae_brownian_eventual_sup_bound {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ∀ᵐ p ∂μ, ∀ᶠ m : ℕ in atTop, ∀ t : ℝ≥0, t ≤ (16 : ℝ≥0)^m →
      dist (p t) (p 0) ≤ 33 * (8 : ℝ)^m := by
  filter_upwards [ae_brownian_dilated_grid_good hW] with p hp
  filter_upwards [hp] with m hm
  intro t ht
  let L : ℝ≥0 := (16 : ℝ≥0)^m
  let f (u : ℝ≥0) := p (L*u)
  have hL : 0 < L := by positivity
  have hf : Continuous f := p.continuous.comp (continuous_const.mul continuous_id)
  have ht' : t / L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using ht)
  have hT := brownianGrid_unit_sup_bound hf (by positivity : 0 ≤ (8 : ℝ)^m) hm ht'
  have hEq : L * (t / L) = t := by rw [mul_comm, div_mul_cancel₀ _ hL.ne']
  simpa only [f, hEq, mul_zero] using hT

/-- Brownian motion grows sublinearly almost surely, along the full
nonnegative real time axis. -/
theorem ae_oneSidedBrownian_sublinear {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ∀ᵐ p ∂μ, Tendsto (fun t : ℝ≥0 => p t / (t : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hW.eval_zero_ae_eq_zero, ae_brownian_eventual_sup_bound hW] with p h0 hp
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSmall : Tendsto (fun n : ℕ => (33*8 : ℝ) * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).const_mul
        (33*8 : ℝ)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hSmall.eventually_lt_const hε)
  let m := max m₀ m₁
  filter_upwards [eventually_ge_atTop ((16 : ℝ≥0)^m)] with t ht
  have hOne : (1 : ℝ≥0) ≤ t := (one_le_pow₀ (by norm_num)).trans ht
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near hOne (by norm_num : (1 : ℝ≥0) < 16)
  have hn : m ≤ n := by
    by_contra! h
    have hPow : (16 : ℝ≥0)^(n+1) ≤ 16^m := pow_right_mono₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hPow.trans ht)) hn₂
  have hB := hm₀ (n+1) (by exact (le_max_left m₀ m₁).trans (hn.trans (Nat.le_succ _))) _ hn₂.le
  have htR : 0 < (t : ℝ) := by exact_mod_cast zero_lt_one.trans_le hOne
  have ht₁ : (16 : ℝ)^n ≤ (t : ℝ) := by exact_mod_cast hn₁
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htR]
  calc
    _ = dist (p t) (p 0) / (t : ℝ) := by rw [Real.dist_eq, h0, sub_zero]
    _ ≤ (33 * (8 : ℝ)^(n+1)) / (16 : ℝ)^n := div_le_div₀ (by positivity) hB (by positivity) ht₁
    _ = (33*8 : ℝ) * (1/2 : ℝ)^n := by
      rw [pow_succ, show 33 * ((8 : ℝ)^n * 8) = (33*8 : ℝ) * 8^n by ring,
        mul_div_assoc, ← div_pow]
      norm_num
    _ < ε := hm₁ n ((le_max_right m₀ m₁).trans hn)


/-- Continuity and sublinear growth give a uniform affine bound with
arbitrarily small positive slope. -/
theorem exists_oneSidedPath_abs_le_add_mul {p : OneSidedRealPath}
    (hp : Tendsto (fun t : ℝ≥0 => p t / (t : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ t : ℝ≥0, |p t| ≤ (C : ℝ) + ε * (t : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hp) ε hε)
  let T : ℝ≥0 := max T₀ 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine ⟨⟨max 0 D, le_max_left _ _⟩, ?_⟩
  intro t
  change |p t| ≤ max 0 D + ε * (t : ℝ)
  by_cases ht : T ≤ t
  · have hPos : 0 < (t : ℝ) := hT.trans_le ht
    have h := hT₀ t ((le_max_left T₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hPos] at h
    exact ((div_lt_iff₀ hPos).mp h).le.trans (le_add_of_nonneg_left (le_max_left _ _))
  · have h := hD t (show t ∈ Icc 0 T from ⟨by positivity, (not_le.mp ht).le⟩)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))

end SineBetaMom

end
