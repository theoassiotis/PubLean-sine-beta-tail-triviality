module

public import CollisionNoncollision.QuasiContinuousAlgebra

/-! Form-norm convergence has a subsequence converging outside a capacity-null set. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem exists_unitClip_test_of_capacity_lt {μ : Law} (hcl : Closable μ)
    {A : Set Configuration} {δ : ℝ≥0∞} (hA : capacity μ A < δ) :
    ∃ (O : Set Configuration) (u : Configuration → ℝ), IsOpen O ∧ A ⊆ O ∧
      ClosedDomain μ u ∧ (∀ θ, u θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ u θ) ∧ formNormSq μ u < δ := by
  simp only [capacity, openCapacity, iInf_lt_iff] at hA
  obtain ⟨O, hO, u, hu, hcost⟩ := hA
  refine ⟨O, unitClip ∘ u, hO.1, hO.2, hu.1.unitClip,
    fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩, ?_,
    (formNormSq_unitClip_le hcl hu.1).trans_lt hcost⟩
  exact hu.2.mono fun θ hθ => by change 1 ≤ unitClip (u θ); rw [unitClip_of_one_le hθ]

/-- A capacity Borel--Cantelli estimate obtained directly by summing actual
closed-domain tests. The sets themselves need not be measurable. -/
theorem capacity_tail_inter_eq_zero_of_geometric {μ : Law} (hcl : Closable μ)
    (A : ℕ → Set Configuration)
    (hA : ∀ j, capacity μ (A j) < ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2)) :
    capacity μ (⋂ n : ℕ, ⋃ j : ℕ, A (n + j)) = 0 := by
  choose O u hO hSub hd h01 hadm hcost using fun j => exists_unitClip_test_of_capacity_lt hcl (hA j)
  have hbound (n : ℕ) : capacity μ (⋂ m : ℕ, ⋃ j : ℕ, A (m + j)) ≤
      2 * ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ n) ^ 2) := by
    let b (j : ℕ) := (1 / 2 : ℝ) ^ (n + j)
    have hb0 (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
    have hbs : Summable b := by
      simpa only [b, pow_add] using
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ((1 / 2 : ℝ) ^ n)
    have hsum : (∑' j, b j) = 2 * (1 / 2 : ℝ) ^ n := by
      simp only [b, pow_add]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
      ring
    obtain ⟨v, _, hv, hvCost, hvDom⟩ := exists_nonnegative_closed_series hcl
      (fun j => u (n + j)) (fun j => hd (n + j)) (fun j θ => (h01 (n + j) θ).1)
      b hb0 hbs (fun j => (hcost (n + j)).le)
    have hOpen : IsOpen (⋃ j, O (n + j)) := isOpen_iUnion fun j => hO (n + j)
    have hAdm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (⋃ j, O (n + j)), 1 ≤ v θ := by
      apply (ae_restrict_iff' hOpen.measurableSet).mpr
      have hAll : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ j, θ ∈ O (n + j) → 1 ≤ u (n + j) θ :=
        ae_all_iff.mpr fun j => (ae_restrict_iff' (hO (n + j)).measurableSet).mp (hadm (n + j))
      filter_upwards [hvDom, hAll] with θ hθ hθAll hθO
      obtain ⟨j, hj⟩ := mem_iUnion.mp hθO
      exact (hθAll j hj).trans (hθ j)
    have hSubset : (⋂ m : ℕ, ⋃ j : ℕ, A (m + j)) ⊆ ⋃ j, O (n + j) := by
      intro θ hθ
      obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hθ n)
      exact mem_iUnion.mpr ⟨j, hSub (n + j) hj⟩
    exact (capacity_le_closed_test hOpen hSubset hv hAdm).trans (by simpa only [hsum] using hvCost)
  have hr : Tendsto (fun n : ℕ => (2 * (1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).pow 2
  have ht := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (ENNReal.tendsto_ofReal hr) (Or.inr (by norm_num))
  simp only [ENNReal.ofReal_zero, mul_zero] at ht
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall hbound)) bot_le

theorem quasiEverywhere_tendsto_of_geometric_capacity {μ : Law} (hcl : Closable μ)
    (u : ℕ → Configuration → ℝ) (f : Configuration → ℝ)
    (hcap : ∀ j, capacity μ {θ | (1 / 2 : ℝ) ^ j < |u j θ - f θ|} <
      ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2)) :
    QuasiEverywhere μ (fun θ => Tendsto (fun j => u j θ) atTop (𝓝 (f θ))) := by
  let A (j : ℕ) := {θ : Configuration | (1 / 2 : ℝ) ^ j < |u j θ - f θ|}
  let B := ⋂ n : ℕ, ⋃ j : ℕ, A (n + j)
  have hB : capacity μ B = 0 := capacity_tail_inter_eq_zero_of_geometric hcl A hcap
  have hgood (θ : Configuration) (hθ : θ ∉ B) : Tendsto (fun j => u j θ) atTop (𝓝 (f θ)) := by
    have hh : ∃ n : ℕ, ∀ j : ℕ, |u (n + j) θ - f θ| ≤ (1 / 2 : ℝ) ^ (n + j) := by
      simpa only [B, A, mem_iInter, mem_iUnion, mem_ofPred_eq, not_forall, not_exists, not_lt] using hθ
    obtain ⟨n, hn⟩ := hh
    have ht : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (n + j)) atTop (𝓝 0) := by
      simpa only [Nat.add_comm, Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
          (tendsto_add_atTop_nat n)
    have hdist : Tendsto (fun j => dist (u (n + j) θ) (f θ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => dist_nonneg) (fun j => by simpa only [Real.dist_eq] using hn j)
    exact (tendsto_add_atTop_iff_nat n).mp (by
      simpa only [Nat.add_comm, Function.comp_def] using tendsto_iff_dist_tendsto_zero.mpr hdist)
  exact le_antisymm ((capacity_mono μ (show
    {θ | ¬ Tendsto (fun j => u j θ) atTop (𝓝 (f θ))} ⊆ B from
      fun θ hθ => by by_contra hh; exact hθ (hgood θ hh))).trans_eq hB) bot_le

/-- Form-norm convergence of actual quasi-continuous versions admits a
strictly increasing subsequence converging outside a set of capacity zero. -/
theorem exists_strictMono_quasiEverywhere_tendsto_of_formNormSq_tendsto_zero
    {μ : Law} (hcl : Closable μ) (u : ℕ → Configuration → ℝ) (f : Configuration → ℝ)
    (hu : ∀ n, ClosedDomain μ (u n)) (hf : ClosedDomain μ f)
    (hqu : ∀ n, QuasiContinuous μ (u n)) (hqf : QuasiContinuous μ f)
    (hlim : Tendsto (fun n => formNormSq μ (u n - f)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      QuasiEverywhere μ (fun θ => Tendsto (fun j => u (ns j) θ) atTop (𝓝 (f θ))) := by
  have hsmall (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
      8 * ENNReal.ofReal ((((1 / 2 : ℝ) ^ j)⁻¹) ^ 2) * formNormSq μ (u n - f) <
        ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) := by
    have ht := ENNReal.Tendsto.const_mul
      (a := 8 * ENNReal.ofReal ((((1 / 2 : ℝ) ^ j)⁻¹) ^ 2)) hlim
      (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
    simp only [mul_zero] at ht
    have hp : 0 < ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) := by positivity
    exact eventually_atTop.mp (ht.eventually (gt_mem_nhds hp))
  choose N hN using hsmall
  let ns : ℕ → ℕ := Nat.rec (N 0) (fun j k => Max.max (k + 1) (N (j + 1)))
  have hns : StrictMono ns := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (ns j)).trans_le (le_max_left _ _)
  have hNns (j : ℕ) : N j ≤ ns j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  refine ⟨ns, hns, quasiEverywhere_tendsto_of_geometric_capacity hcl (fun j => u (ns j)) f ?_⟩
  intro j
  exact (capacity_abs_superlevel_le hcl ((hu (ns j)).sub hf) ((hqu (ns j)).sub hcl hqf)
    (by positivity : 0 < (1 / 2 : ℝ) ^ j)).trans_lt (hN j (ns j) (hNns j))

end
end CollisionNoncollision
end
