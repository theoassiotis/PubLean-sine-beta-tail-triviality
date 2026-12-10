module

public import CollisionNoncollision.NestExceptional
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Borel quasi-continuous representatives for every element of the actual closed form. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter Function
open scoped Classical ENNReal Topology
noncomputable section

theorem ClosedDomain.smul {μ : Law} {f : Configuration → ℝ}
    (hf : ClosedDomain μ f) (c : ℝ) : ClosedDomain μ (c • f) := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hf.choose_spec.1).mp hf.choose_spec
  have hg : ((hf.choose_spec.1.const_smul c).toLp (c • f), c • v) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.choose_spec.1.toLp_const_smul]
    exact (closedEnergyHilbertGraph μ).smul_mem c hv
  exact ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (hf.choose_spec.1.const_smul c)).mpr
    ⟨c • v, hg, rfl⟩⟩

theorem formNormSq_smul {μ : Law} (hcl : Closable μ) {f : Configuration → ℝ}
    (hf : ClosedDomain μ f) (c : ℝ) :
    formNormSq μ (c • f) = ENNReal.ofReal (c ^ 2) * formNormSq μ f := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hf.choose_spec.1).mp hf.choose_spec
  have hg : ((hf.choose_spec.1.const_smul c).toLp (c • f), c • v) ∈ closedEnergyHilbertGraph μ := by
    rw [hf.choose_spec.1.toLp_const_smul]
    exact (closedEnergyHilbertGraph μ).smul_mem c hv
  have hL : l2DistanceSq μ (c • f) 0 = ENNReal.ofReal (c ^ 2) * l2DistanceSq μ f 0 := by
    simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
    rw [eLpNorm_const_smul, mul_pow, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [formNormSq, formNormSq, closedEnergy_eq_energyHilbert_norm hcl _ hg,
    closedEnergy_eq_energyHilbert_norm hcl _ hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _), hL, mul_add]

theorem formNormSq_neg {μ : Law} (hcl : Closable μ) {f : Configuration → ℝ}
    (hf : ClosedDomain μ f) : formNormSq μ (-f) = formNormSq μ f := by
  simpa only [neg_one_smul, neg_one_sq, ENNReal.ofReal_one, one_mul] using formNormSq_smul hcl hf (-1)

theorem formNormSq_sub_le {μ : Law} (hcl : Closable μ) {f g : Configuration → ℝ}
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) :
    formNormSq μ (f - g) ≤ 2 * formNormSq μ f + 2 * formNormSq μ g := by
  have hng : ClosedDomain μ (-g) := by simpa only [neg_one_smul] using hg.smul (-1)
  simpa only [← sub_eq_add_neg, formNormSq_neg hcl hg] using formNormSq_add_le hcl hf hng

private def qcIncrementTest (u : ℕ → Configuration → ℝ) (j : ℕ) : Configuration → ℝ :=
  (unitClip ∘ ((2 : ℝ) ^ j • (u (j + 1) - u j))) +
    (unitClip ∘ (-((2 : ℝ) ^ j) • (u (j + 1) - u j)))

private theorem qcIncrementTest_nonneg (u : ℕ → Configuration → ℝ) (j : ℕ) (θ : Configuration) :
    0 ≤ qcIncrementTest u j θ := add_nonneg (unitClip_nonneg _) (unitClip_nonneg _)

private theorem qcIncrementTest_one_le {u : ℕ → Configuration → ℝ} {j : ℕ} {θ : Configuration}
    (h : ((1 / 2 : ℝ) ^ j) < |u (j + 1) θ - u j θ|) : 1 ≤ qcIncrementTest u j θ := by
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hinv : ((1 / 2 : ℝ) ^ j) = ((2 : ℝ) ^ j)⁻¹ := by rw [one_div, inv_pow]
  rw [hinv] at h
  have hh : (1 : ℝ) / (2 : ℝ) ^ j < |u (j + 1) θ - u j θ| := by
    simpa only [one_div] using h
  have ha : 1 < (2 : ℝ) ^ j * |u (j + 1) θ - u j θ| := by
    simpa only [mul_comm] using (div_lt_iff₀ hp).mp hh
  rcases le_total 0 (u (j + 1) θ - u j θ) with hpos | hneg
  · rw [abs_of_nonneg hpos] at ha
    change 1 ≤ unitClip ((2 : ℝ) ^ j * (u (j + 1) θ - u j θ)) + _
    rw [unitClip_of_one_le ha.le]
    exact le_add_of_nonneg_right (unitClip_nonneg _)
  · rw [abs_of_nonpos hneg] at ha
    change 1 ≤ _ + unitClip (-((2 : ℝ) ^ j) * (u (j + 1) θ - u j θ))
    have he : -((2 : ℝ) ^ j) * (u (j + 1) θ - u j θ) =
      (2 : ℝ) ^ j * -(u (j + 1) θ - u j θ) := by ring
    rw [he, unitClip_of_one_le ha.le]
    exact le_add_of_nonneg_left (unitClip_nonneg _)

private theorem qcIncrementTest_cost {μ : Law} (hcl : Closable μ)
    (u : ℕ → Configuration → ℝ) (hu : ∀ j, ClosedDomain μ (u j)) (j : ℕ) :
    ClosedDomain μ (qcIncrementTest u j) ∧
      formNormSq μ (qcIncrementTest u j) ≤
        4 * ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) * formNormSq μ (u (j + 1) - u j) := by
  have hd := (hu (j + 1)).sub (hu j)
  have hp := (hd.smul ((2 : ℝ) ^ j)).unitClip
  have hn := (hd.smul (-((2 : ℝ) ^ j))).unitClip
  refine ⟨hp.add hn, ?_⟩
  refine (formNormSq_add_le hcl hp hn).trans ?_
  have h1 := formNormSq_unitClip_le hcl (hd.smul ((2 : ℝ) ^ j))
  have h2 := formNormSq_unitClip_le hcl (hd.smul (-((2 : ℝ) ^ j)))
  rw [formNormSq_smul hcl hd] at h1 h2
  rw [neg_sq] at h2
  exact (add_le_add (mul_le_mul' (le_rfl : (2 : ℝ≥0∞) ≤ 2) h1) (mul_le_mul' (le_rfl : (2 : ℝ≥0∞) ≤ 2) h2)).trans_eq (by ring)

private theorem qcIncrementTest_budget {μ : Law} (hcl : Closable μ)
    (u : ℕ → Configuration → ℝ) (hu : ∀ j, ClosedDomain μ (u j))
    (hb : ∀ j, formNormSq μ (u (j + 1) - u j) ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 16)) (j : ℕ) :
    formNormSq μ (qcIncrementTest u j) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ 2) := by
  refine (qcIncrementTest_cost hcl u hu j).2.trans ?_
  refine (mul_le_mul' (le_rfl : (4 * ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2)) ≤ _) (hb j)).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  have he : ((2 : ℝ) ^ j) ^ 2 * (1 / 16 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
    norm_num
  have he2 : ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [he2]
  have hrewrite : 4 * (((2 : ℝ) ^ j) ^ 2 * ((1 / 16 : ℝ) ^ j / 16)) =
      (1 / 4 : ℝ) ^ j / 4 := by rw [← mul_div_assoc, he]; ring
  rw [hrewrite]
  exact div_le_self (by positivity) (by norm_num)

private def qcGoodSet (u : ℕ → Configuration → ℝ) (n : ℕ) : Set Configuration :=
  {θ | ∀ j, n ≤ j → |u (j + 1) θ - u j θ| ≤ (1 / 2 : ℝ) ^ j}

private theorem qcGoodSet_isNest {μ : Law} (hcl : Closable μ)
    (u : ℕ → Configuration → ℝ) (hc : ∀ j, Continuous (u j))
    (hu : ∀ j, ClosedDomain μ (u j))
    (hb : ∀ j, formNormSq μ (u (j + 1) - u j) ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 16)) :
    IsNest μ (qcGoodSet u) := by
  have hmono : Monotone (qcGoodSet u) := fun m n hmn θ hθ j hj => hθ j (hmn.trans hj)
  have hclosed (n : ℕ) : IsClosed (qcGoodSet u n) := by
    have he : qcGoodSet u n = ⋂ j, ⋂ (_ : n ≤ j),
        {θ | |u (j + 1) θ - u j θ| ≤ (1 / 2 : ℝ) ^ j} := by ext θ; simp [qcGoodSet]
    rw [he]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((hc (j + 1)).sub (hc j)).abs continuous_const
  have htest (n : ℕ) : ∃ v : Configuration → ℝ, ClosedDomain μ v ∧
      (∀ θ, v θ ∈ Icc 0 1) ∧ (∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ qcGoodSet u n → v θ = 1) ∧
      formNormSq μ v ≤ 2 * ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ n) ^ 2) := by
    let b (j : ℕ) := (1 / 2 : ℝ) ^ (n + j)
    have hb0 (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
    have hbs : Summable b := by
      simpa only [b, pow_add] using
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ((1 / 2 : ℝ) ^ n)
    have hsum : (∑' j, b j) = 2 * (1 / 2 : ℝ) ^ n := by
      simp only [b, pow_add]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
      ring
    obtain ⟨v, _, hv, hcost, hdom⟩ := exists_nonnegative_closed_series hcl
      (fun j => qcIncrementTest u (n + j)) (fun j => (qcIncrementTest_cost hcl u hu (n + j)).1)
      (fun j θ => qcIncrementTest_nonneg u (n + j) θ) b hb0 hbs
      (fun j => qcIncrementTest_budget hcl u hu hb (n + j))
    refine ⟨unitClip ∘ v, hv.unitClip, fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩, ?_, ?_⟩
    · filter_upwards [hdom] with θ hθ hn
      have hbad : ∃ j, n ≤ j ∧ (1 / 2 : ℝ) ^ j < |u (j + 1) θ - u j θ| := by
        simpa only [qcGoodSet, mem_ofPred_eq, not_forall, not_le, exists_prop] using hn
      obtain ⟨j, hj, hbad⟩ := hbad
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact unitClip_of_one_le ((qcIncrementTest_one_le hbad).trans (hθ k))
    · exact (formNormSq_unitClip_le hcl hv).trans (by simpa only [hsum] using hcost)
  choose v hv h01 hone hcost using htest
  apply isNest_of_unit_form_tests hcl hmono hclosed v hv h01 hone
  have ht : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ n) ^ 2)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => (2 * (1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).pow 2
    have hh := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
      (ENNReal.tendsto_ofReal hr)
      (Or.inr (by norm_num))
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hcost

private theorem qcGoodSet_pointwise {u : ℕ → Configuration → ℝ} {n : ℕ}
    {θ : Configuration} (hθ : θ ∈ qcGoodSet u n) :
    Tendsto (fun j => u j θ) atTop (𝓝 (limUnder atTop (fun j => u j θ))) := by
  have hstep (j : ℕ) : dist (u (n + j) θ) (u (n + (j + 1)) θ) ≤
      (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ j := by
    simpa only [Real.dist_eq, abs_sub_comm, pow_add, Nat.add_assoc] using
      hθ (n + j) (Nat.le_add_right n j)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) ((1 / 2 : ℝ) ^ n) (by norm_num) hstep)
  have ht : Tendsto (fun j => u j θ) atTop (𝓝 a) :=
    (tendsto_add_atTop_iff_nat n).mp (by simpa only [Nat.add_comm, Function.comp_def] using ha)
  rwa [ht.limUnder_eq]

private theorem qcGoodSet_uniform {u : ℕ → Configuration → ℝ} (n : ℕ) :
    TendstoUniformlyOn (fun j θ => u (n + j) θ)
      (fun θ => limUnder atTop (fun j => u j θ)) atTop (qcGoodSet u n) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ j / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_const_nhds (x := (1 / 2 : ℝ) ^ n)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).div_const (1 - 1 / 2)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj θ hθ
  have hstep (k : ℕ) : dist (u (n + k) θ) (u (n + (k + 1)) θ) ≤
      (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
    simpa only [Real.dist_eq, abs_sub_comm, pow_add, Nat.add_assoc] using
      hθ (n + k) (Nat.le_add_right n k)
  have ha := (qcGoodSet_pointwise hθ).comp (tendsto_add_atTop_nat n)
  have hh := dist_le_of_le_geometric_of_tendsto (1 / 2) ((1 / 2 : ℝ) ^ n) (by norm_num : (1 / 2 : ℝ) < 1)
    hstep (by simpa only [Nat.add_comm, Function.comp_def] using ha) j
  rw [dist_comm]
  exact hh.trans_lt hj

/-- A fast form-Cauchy sequence of continuous representatives has a Borel
quasi-continuous limit and converges to it quasi everywhere. -/
theorem exists_borel_quasiContinuous_of_fast_sequence {μ : Law} (hcl : Closable μ)
    (u : ℕ → Configuration → ℝ) (hc : ∀ j, Continuous (u j))
    (hu : ∀ j, ClosedDomain μ (u j))
    (hb : ∀ j, formNormSq μ (u (j + 1) - u j) ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 16))
    {f : Configuration → ℝ} (huf : TendstoInMeasure (μ : Measure Configuration) u atTop f) :
    ∃ g : Configuration → ℝ, Measurable g ∧ f =ᵐ[(μ : Measure Configuration)] g ∧
      QuasiContinuous μ g ∧ QuasiEverywhere μ
        (fun θ => Tendsto (fun j => u j θ) atTop (𝓝 (g θ))) := by
  let g (θ : Configuration) := limUnder atTop (fun j => u j θ)
  have hg : Measurable g := (StronglyMeasurable.limUnder
    (fun j => (hc j).measurable.stronglyMeasurable)).measurable
  have hn := qcGoodSet_isNest hcl u hc hu hb
  have hfull : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∈ ⋃ n, qcGoodSet u n := by
    apply ae_iff.mpr
    exact le_antisymm ((measure_le_capacity μ _).trans_eq hn.capacity_compl_iUnion_eq_zero) bot_le
  obtain ⟨ns, hns, hpoint⟩ := huf.exists_seq_tendsto_ae
  have he : f =ᵐ[(μ : Measure Configuration)] g := by
    filter_upwards [hfull, hpoint] with θ hθ hfθ
    obtain ⟨n, hnθ⟩ := mem_iUnion.mp hθ
    exact tendsto_nhds_unique hfθ ((qcGoodSet_pointwise hnθ).comp hns.tendsto_atTop)
  refine ⟨g, hg, he, ⟨qcGoodSet u, hn, ?_⟩, ?_⟩
  · intro n
    exact (qcGoodSet_uniform n).continuousOn (Eventually.of_forall fun j =>
      (hc (n + j)).continuousOn).frequently
  · have hsub : {θ | ¬ Tendsto (fun j => u j θ) atTop (𝓝 (g θ))} ⊆ (⋃ n, qcGoodSet u n)ᶜ := by
      intro θ hθ hmem
      obtain ⟨n, hnθ⟩ := mem_iUnion.mp hmem
      exact hθ (qcGoodSet_pointwise hnθ)
    exact le_antisymm ((capacity_mono μ hsub).trans_eq hn.capacity_compl_iUnion_eq_zero) bot_le

private theorem exists_fast_core_approximants {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    ∃ u : ℕ → Configuration → ℝ, (∀ j, IsCore μ (u j)) ∧
      (∀ j, ClosedDomain μ (u j)) ∧
      (∀ j, formNormSq μ (f - u j) < ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 256)) ∧
      (∀ j, formNormSq μ (u (j + 1) - u j) ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 16)) ∧
      TendstoInMeasure (μ : Measure Configuration) u atTop f := by
  have hδ (j : ℕ) : 0 < ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 256) := by positivity
  choose u hu hd he using fun j => formDense_core hcl f hf _ (hδ j)
  refine ⟨u, hu, hd, he, ?_, ?_⟩
  · intro j
    have hid : u (j + 1) - u j = (f - u j) - (f - u (j + 1)) := by ext θ; simp only [Pi.sub_apply]; ring
    rw [hid]
    refine (formNormSq_sub_le hcl (hf.sub (hd j)) (hf.sub (hd (j + 1)))).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl (he j).le) (mul_le_mul' le_rfl (he (j + 1)).le)).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    nlinarith [show 0 ≤ (1 / 16 : ℝ) ^ j by positivity]
  · have hbound (j : ℕ) : eLpNorm (u j - f) 2 (μ : Measure Configuration) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
      have hm : l2DistanceSq μ (f - u j) 0 ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 256) :=
        (le_add_self : l2DistanceSq μ (f - u j) 0 ≤ formNormSq μ (f - u j)).trans (he j).le
      simp only [l2DistanceSq, Pi.zero_apply, sub_zero] at hm
      rw [eLpNorm_sub_comm] at hm
      have hpow : eLpNorm (u j - f) 2 (μ : Measure Configuration) ^ (2 : ℕ) ≤
          (ENNReal.ofReal ((1 / 4 : ℝ) ^ j)) ^ (2 : ℕ) := by
        refine hm.trans ?_
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 4 : ℝ) ^ j)]
        apply ENNReal.ofReal_le_ofReal
        have hh : ((1 / 4 : ℝ) ^ j) ^ 2 = (1 / 16 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rw [hh]
        exact div_le_self (by positivity) (by norm_num)
      exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
        (by simpa only [ENNReal.rpow_two] using hpow)
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))))
      (fun _ => bot_le) hbound

/-- Every actual closed-domain function has a Borel quasi-continuous version. -/
theorem exists_borel_quasiContinuous_version {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    ∃ g : Configuration → ℝ, Measurable g ∧ f =ᵐ[(μ : Measure Configuration)] g ∧ QuasiContinuous μ g := by
  obtain ⟨u, hu, hd, _, hb, huf⟩ := exists_fast_core_approximants hcl hf
  obtain ⟨g, hgm, hfg, hgq, _⟩ := exists_borel_quasiContinuous_of_fast_sequence hcl u
    (fun j => (hu j).1.continuous) hd hb huf
  exact ⟨g, hgm, hfg, hgq⟩

theorem ClosedDomain.hasQuasiContinuousVersion {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) : HasQuasiContinuousVersion μ f := by
  obtain ⟨g, _, hfg, hgq⟩ := exists_borel_quasiContinuous_version hcl hf
  exact ⟨g, hfg, hgq⟩

/-- The Borel version can be chosen together with actual common-core
approximants converging in form norm and quasi everywhere. -/
theorem exists_core_sequence_borel_quasiContinuous_version {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    ∃ (u : ℕ → Core μ) (g : Configuration → ℝ), Measurable g ∧
      f =ᵐ[(μ : Measure Configuration)] g ∧ QuasiContinuous μ g ∧
      Tendsto (fun j => formNormSq μ (f - (u j).val)) atTop (𝓝 0) ∧
      QuasiEverywhere μ (fun θ => Tendsto (fun j => (u j).val θ) atTop (𝓝 (g θ))) := by
  obtain ⟨u, hu, hd, he, hb, huf⟩ := exists_fast_core_approximants hcl hf
  obtain ⟨g, hgm, hfg, hgq, hq⟩ := exists_borel_quasiContinuous_of_fast_sequence hcl u
    (fun j => (hu j).1.continuous) hd hb huf
  refine ⟨fun j => ⟨u j, hu j⟩, g, hgm, hfg, hgq, ?_, hq⟩
  have ht : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / 16 : ℝ) ^ j / 256)) atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num)).div_const 256))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun j => (he j).le)

/-- A quantitative capacity bound for the actual superlevel set of a
quasi-continuous representative. The absolute constant is immaterial for
fast-subsequence and exceptional-set arguments. -/
theorem capacity_abs_superlevel_le {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) (hqc : QuasiContinuous μ f)
    {r : ℝ} (hr : 0 < r) :
    capacity μ {θ | r < |f θ|} ≤ 8 * ENNReal.ofReal ((r⁻¹) ^ 2) * formNormSq μ f := by
  let c := r⁻¹
  let v := (unitClip ∘ (c • f)) + (unitClip ∘ ((-c) • f))
  have hp := (hf.smul c).unitClip
  have hn := (hf.smul (-c)).unitClip
  have hv : ClosedDomain μ v := hp.add hn
  have hv0 (θ : Configuration) : 0 ≤ v θ := add_nonneg (unitClip_nonneg _) (unitClip_nonneg _)
  have hv1 (θ : Configuration) (hθ : r < |f θ|) : 1 ≤ v θ := by
    have hs : 1 < c * |f θ| := by
      dsimp [c]
      rw [inv_mul_eq_div]
      exact (lt_div_iff₀ hr).mpr (by simpa using hθ)
    rcases le_total 0 (f θ) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hs
      change 1 ≤ unitClip (c * f θ) + unitClip (-c * f θ)
      rw [unitClip_of_one_le hs.le]
      exact le_add_of_nonneg_right (unitClip_nonneg _)
    · rw [abs_of_nonpos hneg] at hs
      have he : -c * f θ = c * -f θ := by ring
      change 1 ≤ unitClip (c * f θ) + unitClip (-c * f θ)
      rw [he, unitClip_of_one_le hs.le]
      exact le_add_of_nonneg_left (unitClip_nonneg _)
  have hvCost : formNormSq μ v ≤ 4 * ENNReal.ofReal (c ^ 2) * formNormSq μ f := by
    have h1 := formNormSq_unitClip_le hcl (hf.smul c)
    have h2 := formNormSq_unitClip_le hcl (hf.smul (-c))
    rw [formNormSq_smul hcl hf] at h1 h2
    rw [neg_sq] at h2
    exact (formNormSq_add_le hcl hp hn).trans
      ((add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)).trans_eq (by ring))
  obtain ⟨F, hF, hfF⟩ := hqc
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hδ : 0 < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos_iff.mpr ⟨by exact_mod_cast hε.ne', by norm_num⟩
  obtain ⟨a, ⟨k, ha⟩, had, hcost⟩ := hF.2.2 (fun _ => 1) (closedDomain_const μ 1) _ hδ
  let q := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - a)
  have hqd : ClosedDomain μ q := ((closedDomain_const μ 1).sub had).unitClip
  have hqCost : formNormSq μ q ≤ (ε : ℝ≥0∞) / 2 :=
    (formNormSq_unitClip_le hcl ((closedDomain_const μ 1).sub had)).trans hcost.le
  obtain ⟨O, hO, hOS⟩ := continuousOn_iff'.mp ((hfF k).abs) (Ioi r) isOpen_Ioi
  let W := O ∪ (F k)ᶜ
  have hW : IsOpen W := hO.union (hF.2.1 k).isOpen_compl
  have hSub : {θ | r < |f θ|} ⊆ W := by
    intro θ hθ
    by_cases hθF : θ ∈ F k
    · exact Or.inl ((hOS ▸ (show θ ∈ (fun θ => |f θ|) ⁻¹' Ioi r ∩ F k from ⟨hθ, hθF⟩)).1)
    · exact Or.inr hθF
  have hAdm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict W, 1 ≤ (v + q) θ := by
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [ha] with θ hθ hθW
    by_cases hθF : θ ∈ F k
    · have hθO : θ ∈ O := hθW.resolve_right (by simpa using hθF)
      have hlevel : r < |f θ| := (hOS.symm ▸ (show θ ∈ O ∩ F k from ⟨hθO, hθF⟩)).1
      exact (hv1 θ hlevel).trans (le_add_of_nonneg_right (unitClip_nonneg _))
    · have hq : q θ = 1 := by simp [q, hθ hθF, unitClip]
      change 1 ≤ v θ + q θ
      rw [hq]
      exact le_add_of_nonneg_left (hv0 θ)
  refine (capacity_le_closed_test hW hSub (hv.add hqd) hAdm).trans ?_
  refine (formNormSq_add_le hcl hv hqd).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hvCost) (mul_le_mul' le_rfl hqCost)).trans_eq ?_
  rw [ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  dsimp only [c]
  ring

end
end CollisionNoncollision
end
