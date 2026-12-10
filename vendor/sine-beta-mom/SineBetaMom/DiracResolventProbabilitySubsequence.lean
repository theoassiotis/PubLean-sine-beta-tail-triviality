module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Countably many real errors converging to zero in measure admit a single
subsequence along which every error converges almost everywhere. -/
theorem exists_strictMono_ae_tendsto_zero_of_countable_controls
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {error : ℕ → ℕ → Ω → ℝ}
    (hError : ∀ j, TendstoInMeasure μ (error j) atTop (fun _ => 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => error j (r n) ω) atTop (𝓝 0) := by
  let cutoff (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  let budget (k : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k
  let bad (k i : ℕ) := ⋃ j ∈ Finset.range (k + 1), {ω | cutoff k ≤ |error j i ω|}
  have hCutPos (k : ℕ) : 0 < cutoff k := by
    dsimp [cutoff]
    positivity
  have hBudgetPos (k : ℕ) : 0 < budget k := by
    exact ENNReal.pow_pos (by norm_num) _
  have hSmall (k : ℕ) : ∀ᶠ i in atTop, μ (bad k i) ≤ budget k := by
    let allowance : ℝ≥0∞ := budget k / ((k : ℝ≥0∞) + 1)
    have hAllowance : 0 < allowance := ENNReal.div_pos (hBudgetPos k).ne' (by simp)
    have hEach j : ∀ᶠ i in atTop, μ {ω | cutoff k ≤ |error j i ω|} ≤ allowance := by
      have h := tendstoInMeasure_iff_norm.mp (hError j) (cutoff k) (hCutPos k)
      simpa only [sub_zero, Real.norm_eq_abs] using
        (ENNReal.tendsto_nhds_zero.mp h) allowance hAllowance
    filter_upwards [(Finset.eventually_all (Finset.range (k+1))).mpr (fun j _ => hEach j)]
      with i hi
    calc
      μ (bad k i) ≤ ∑ j ∈ Finset.range (k+1), μ {ω | cutoff k ≤ |error j i ω|} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (k+1), allowance :=
        Finset.sum_le_sum fun j hj => hi j hj
      _ = budget k := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          allowance]
        exact ENNReal.mul_div_cancel (by positivity) (by simp)
  choose N hN using fun k => eventually_atTop.mp (hSmall k)
  let r : ℕ → ℕ := Nat.rec (N 0) (fun k i => max (N (k + 1)) (i + 1))
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self _).trans_le (le_max_right (N (k+1)) (r k+1))
  have hrN (k : ℕ) : N k ≤ r k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hSummable : (∑' k, μ (bad k (r k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun k => hN k _ (hrN k)))
    simp [budget, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have hCut : Tendsto cutoff atTop (𝓝 0) := by
    simpa [cutoff, one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine ⟨r, hr, (ae_eventually_notMem hSummable).mono fun ω hGood j => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hGood, hCut (gt_mem_nhds hε), eventually_ge_atTop j] with k hk hLess hj
  rw [Real.dist_eq, sub_zero]
  apply lt_trans _ hLess
  apply lt_of_not_ge
  intro h
  exact hk (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩⟩)

end SineBetaMom

end
