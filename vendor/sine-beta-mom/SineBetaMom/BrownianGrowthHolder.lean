module

public import SineBetaMom.BrownianGrowth
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

private theorem holder_grid_distance (n k : ℕ) :
    dist (brownianGridPoint n (k+1)) (brownianGridPoint n k) = ((32 : ℝ)⁻¹)^n := by
  change dist (brownianGridPoint n (k+1) : ℝ) (brownianGridPoint n k : ℝ) = _
  rw [Real.dist_eq, brownianGridPoint_step, abs_of_nonneg (by positivity), inv_pow]

private theorem holder_grid_moment_ratio (α : ℝ) (p n : ℕ) :
    ((((32 : ℝ)⁻¹)^n)^p) / (((((32 : ℝ)⁻¹)^α)^n)^(2*p)) =
      ((32 : ℝ)^(-(p : ℝ)*(1-2*α)))^n := by
  let q : ℝ := (32 : ℝ)⁻¹
  have hq₀ : 0 < q := by norm_num [q]
  have hBase : q^p / ((q^α)^(2*p)) = (32 : ℝ)^(-(p : ℝ)*(1-2*α)) := by
    rw [← Real.rpow_natCast q p, ← Real.rpow_mul_natCast hq₀.le,
      ← Real.rpow_sub hq₀]
    unfold q
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 32), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 32)]
    congr 1
    push_cast
    ring
  change ((q^n)^p) / (((q^α)^n)^(2*p)) = _
  rw [pow_right_comm q n p, pow_right_comm (q^α) n (2*p), ← div_pow, hBase]

private theorem ae_brownian_grid_holder_good {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {α : ℝ} (hα : α < 1/2) :
    ∀ᵐ p ∂μ, ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < M * 32^n,
      dist (p (brownianGridPoint n (k+1))) (p (brownianGridPoint n k)) ≤
        (((32 : ℝ)⁻¹)^α)^n := by
  have hExp : 0 < 1 - 2*α := by linarith
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / (1 - 2*α))
  have hp0 : 0 < p := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1/(1-2*α)).trans hp)
  have hp1 : 1 < (p : ℝ)*(1-2*α) := (div_lt_iff₀ hExp).mp hp
  let a : ℝ := (32 : ℝ)^(-(p : ℝ)*(1-2*α))
  let ρ : ℝ := 32*a
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₀ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ < 1 := by
    have hEq : ρ = (32 : ℝ)^(1 - (p : ℝ)*(1-2*α)) := by
      change (32 : ℝ) * (32 : ℝ)^(-(p : ℝ)*(1-2*α)) = _
      rw [show 1 - (p : ℝ)*(1-2*α) = 1 + (-(p : ℝ)*(1-2*α)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 32), Real.rpow_one]
    rw [hEq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply ae_all_iff.mpr
  intro M
  let E (n k : ℕ) := {w : OneSidedRealPath | (((32 : ℝ)⁻¹)^α)^n ≤
    dist (w (brownianGridPoint n (k+1))) (w (brownianGridPoint n k))}
  let F (n : ℕ) := ⋃ k ∈ Finset.range (M*32^n), E n k
  have hE (n k : ℕ) : μ (E n k) ≤ brownianEvenMoment p * (ENNReal.ofReal a)^n := by
    have h := measure_brownianIncrement_tail hW hp0 (brownianGridPoint n k)
      (brownianGridPoint n (k+1)) (ε := (((32 : ℝ)⁻¹)^α)^n)
      (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _)
    rw [holder_grid_distance, holder_grid_moment_ratio,
      show (32 : ℝ)^(-(p : ℝ)*(1-2*α)) = a from rfl, ENNReal.ofReal_pow ha.le] at h
    exact h
  have hMul : (32 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal ρ := by
    unfold ρ
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  have hF (n : ℕ) : μ (F n) ≤ ((M : ℝ≥0∞) * brownianEvenMoment p) * (ENNReal.ofReal ρ)^n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (M*32^n), μ (E n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (M*32^n), brownianEvenMoment p * (ENNReal.ofReal a)^n :=
        Finset.sum_le_sum fun k _ => hE n k
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        calc
          _ = ((M : ℝ≥0∞) * brownianEvenMoment p) * (((32 : ℝ≥0∞) * ENNReal.ofReal a)^n) := by
            rw [mul_pow]
            ac_rfl
          _ = _ := by rw [hMul]
  have hSum : (∑' n, μ (F n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hF)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (brownianEvenMoment_ne_top p)) ?_
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    exact hρ₁
  filter_upwards [ae_eventually_notMem hSum] with w hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  refine ⟨N, fun n hn k hk => le_of_not_ge fun hBad => hN n hn ?_⟩
  exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hBad⟩

private theorem holderOnWith_of_dist {f : ℝ≥0 → ℝ} {C α : ℝ≥0} {A : Set ℝ≥0}
    (h : ∀ s ∈ A, ∀ t ∈ A, dist (f s) (f t) ≤ (C : ℝ) * dist s t ^ (α : ℝ)) :
    HolderOnWith C α f A := by
  intro s hs t ht
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h s hs t ht)

private theorem holder_grid_to_interval {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {α : ℝ≥0} (hα : 0 < α) {M N : ℕ}
    (hGrid : ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤
        (((32 : ℝ)⁻¹)^(α : ℝ))^n) :
    ∃ C : ℝ≥0, HolderOnWith C α f (Iic (M : ℝ≥0)) := by
  let q : ℝ := (32 : ℝ)⁻¹
  have hq₀ : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  let r : ℝ := q ^ (α : ℝ)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hq₀ _
  have hr₁ : r < 1 := Real.rpow_lt_one hq₀.le hq₁ hα
  have hPow (n : ℕ) : (q^n)^(α : ℝ) = r^n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, mul_comm,
      Real.rpow_mul_natCast hq₀.le]
  have hComp : IsCompact (Iic (M : ℝ≥0)) := by
    have hI : Iic (M : ℝ≥0) = Icc 0 (M : ℝ≥0) := by ext; simp
    rw [hI]
    exact isCompact_Icc
  obtain ⟨D, hD₀, hD⟩ := (Metric.isBounded_iff_exists_ge 0).mp (hComp.image hf).isBounded
  let A : ℝ := (64 * r / (1-r) + 1) / r
  let B : ℝ := D / (q^N)^(α : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨⟨max A B, hA.trans (le_max_left _ _)⟩, holderOnWith_of_dist ?_⟩
  intro s hs t ht
  change dist (f s) (f t) ≤ max A B * dist s t ^ (α : ℝ)
  have hC : 0 ≤ dist s t ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hMax : 0 ≤ max A B := hA.trans (le_max_left _ _)
  by_cases hst : s = t
  · subst t
    simpa only [dist_self] using mul_nonneg hMax hC
  by_cases hClose : dist s t < q^N
  · have hDist₀ : 0 < dist s t := dist_pos.mpr hst
    have hDist₁ : dist s t ≤ 1 := hClose.le.trans (pow_le_one₀ hq₀.le hq₁.le)
    obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near_of_lt_one hDist₀ hDist₁ hq₀ hq₁
    have hn : N ≤ n := by
      by_contra! hnBad
      exact (not_lt_of_ge (pow_right_anti₀ hq₀.le hq₁.le (by omega)))
        (hn₁.trans hClose)
    have hn₂' : dist s t ≤ ((32 : ℝ)^n)⁻¹ := by simpa only [q, inv_pow] using hn₂
    have hNear := brownianGrid_near_bound hf (C := 1) (r := r) zero_le_one hr₀.le hr₁
      (fun n hn k hk => by simpa only [one_mul] using hGrid n hn k hk) hn hs ht hn₂'
    have hR : r^(n+1) ≤ dist s t ^ (α : ℝ) :=
      (hPow (n+1)) ▸ Real.rpow_le_rpow (pow_nonneg hq₀.le _) hn₁.le α.coe_nonneg
    have hDiv : r^n ≤ dist s t ^ (α : ℝ) / r := (le_div_iff₀ hr₀).mpr (by rwa [← pow_succ])
    have hP : 0 ≤ 64 * r / (1-r) + 1 := by positivity
    calc
      _ ≤ (64 * r / (1-r) + 1) * r^n := by simpa only [mul_one] using hNear
      _ ≤ (64 * r / (1-r) + 1) * (dist s t ^ (α : ℝ) / r) :=
        mul_le_mul_of_nonneg_left hDiv hP
      _ = A * dist s t ^ (α : ℝ) := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hC
  · have hFar := hD (mem_image_of_mem f hs) (mem_image_of_mem f ht)
    have hR : (q^N)^(α : ℝ) ≤ dist s t ^ (α : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hq₀.le _) (le_of_not_gt hClose) α.coe_nonneg
    have hPos : 0 < (q^N)^(α : ℝ) := Real.rpow_pos_of_pos (pow_pos hq₀ _) _
    have hB : 0 ≤ B := by unfold B; positivity
    calc
      _ ≤ D := hFar
      _ = B * (q^N)^(α : ℝ) := by unfold B; rw [div_mul_cancel₀ _ hPos.ne']
      _ ≤ B * dist s t ^ (α : ℝ) := mul_le_mul_of_nonneg_left hR hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hC

/-- For each exponent below one half, a real Brownian path is almost
surely Hölder continuous on every bounded time interval. -/
theorem ae_oneSidedBrownian_holderOn {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : (α : ℝ) < 1/2) :
    ∀ᵐ (p : OneSidedRealPath) ∂μ, ∀ M : ℕ, ∃ C : ℝ≥0,
      HolderOnWith C α (fun t => p t) (Iic (M : ℝ≥0)) := by
  filter_upwards [ae_brownian_grid_holder_good hW hα₁] with p hp
  intro M
  obtain ⟨N, hN⟩ := hp M
  exact holder_grid_to_interval p.continuous hα₀ hN


/-- The same full-measure event works for all exponents below one half
and all compact time intervals. -/
theorem ae_oneSidedBrownian_holderOn_all {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ∀ᵐ (p : OneSidedRealPath) ∂μ, ∀ α : ℝ≥0, (α : ℝ) < 1/2 →
      ∀ T : ℝ≥0, ∃ C : ℝ≥0, HolderOnWith C α (fun t => p t) (Iic T) := by
  let Q := {q : ℚ // q ∈ Ioo (0 : ℚ) (1/2)}
  let r (q : Q) : ℝ≥0 := ⟨(q.val : ℝ), by exact_mod_cast q.property.1.le⟩
  have hAlmost : ∀ᵐ (p : OneSidedRealPath) ∂μ, ∀ q : Q, ∀ M : ℕ, ∃ C : ℝ≥0,
      HolderOnWith C (r q) (fun t => p t) (Iic (M : ℝ≥0)) := by
    apply ae_all_iff.mpr
    intro q
    have hq := q.property
    apply ae_oneSidedBrownian_holderOn hW
    · apply NNReal.coe_pos.mp
      change (0 : ℝ) < (q.val : ℝ)
      exact_mod_cast (show (0 : ℚ) < q.val from hq.1)
    · change (q.val : ℝ) < (1/2 : ℝ)
      have hLift : (q.val : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hq.2
      simpa using hLift
  filter_upwards [hAlmost] with p hp
  intro α hα T
  obtain ⟨q, hLower, hUpper⟩ := exists_rat_btwn hα
  have hq₀ : (0 : ℚ) < q := by exact_mod_cast α.coe_nonneg.trans_lt hLower
  have hHalf : (((1/2 : ℚ) : ℝ)) = (1/2 : ℝ) := by norm_num
  have hq₁ : q < (1/2 : ℚ) := Rat.cast_lt.mp (by rwa [hHalf])
  let q' : Q := ⟨q, hq₀, hq₁⟩
  obtain ⟨M, hM⟩ := exists_nat_ge T
  obtain ⟨C, hC⟩ := hp q' M
  have hA (s : ℝ≥0) (hs : s ∈ Iic T) (t : ℝ≥0) (ht : t ∈ Iic T) :
      edist s t ≤ (T : ℝ≥0∞) := by
    have hst : dist s t ≤ (T : ℝ) := by
      change dist (s : ℝ) (t : ℝ) ≤ (T : ℝ)
      rw [Real.dist_eq, abs_sub_le_iff]
      exact ⟨(sub_le_self _ t.coe_nonneg).trans hs, (sub_le_self _ s.coe_nonneg).trans ht⟩
    simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hst
  have hαq : α ≤ r q' := NNReal.coe_le_coe.mp hLower.le
  exact ⟨_, HolderOnWith.of_le hA (hC.mono (Iic_subset_Iic.mpr hM)) hαq⟩

end SineBetaMom

end
