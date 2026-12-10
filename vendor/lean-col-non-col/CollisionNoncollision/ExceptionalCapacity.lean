module

public import CollisionNoncollision.ClosedMarkovProperty
public import CollisionNoncollision.CapacityBasics
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Countable unions of null sets for the actual outer 1-capacity.
The admissible tests are selected from its defining infima, clipped, and
summed in the exact closed energy Hilbert graph. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- Capacity zero supplies arbitrarily cheap, nonnegative bounded actual
closed-domain tests on open neighborhoods. -/
theorem exists_unitClip_test_of_capacity_eq_zero {μ : Law} (hclos : Closable μ)
    {A : Set Configuration} (hA : capacity μ A = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (O : Set Configuration) (f : Configuration → ℝ),
      IsOpen O ∧ A ⊆ O ∧ ClosedDomain μ f ∧ (∀ θ, f θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ f θ) ∧ formNormSq μ f < δ := by
  have hlt : capacity μ A < δ := hA ▸ hδ
  simp only [capacity, openCapacity, iInf_lt_iff] at hlt
  obtain ⟨O, hO, f, hf, hcost⟩ := hlt
  refine ⟨O, unitClip ∘ f, hO.1, hO.2, hf.1.unitClip,
    (fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩), ?_,
    (formNormSq_unitClip_le hclos hf.1).trans_lt hcost⟩
  filter_upwards [hf.2] with θ hθ
  change 1 ≤ unitClip (f θ)
  rw [unitClip_of_one_le hθ]

private theorem l2DistanceSq_zero_ofReal_norm {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) :
    l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
  rw [← Lp.edist_toLp_zero f hf, edist_dist, dist_zero_right,
    ← ENNReal.ofReal_pow (norm_nonneg _)]


/-- Positive closed-domain series are summed in the actual closed graph.
The summable scalar budget controls the resulting graph norm and retains
almost-everywhere domination of every actual function summand. -/
theorem exists_nonnegative_closed_series {μ : Law} (hclos : Closable μ)
    (u : ℕ → Configuration → ℝ) (hu : ∀ j, ClosedDomain μ (u j))
    (hu0 : ∀ j θ, 0 ≤ u j θ) (b : ℕ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hb : Summable b)
    (hcost : ∀ j, formNormSq μ (u j) ≤ ENNReal.ofReal (b j ^ 2)) :
    ∃ f : Configuration → ℝ, Measurable f ∧ ClosedDomain μ f ∧
      formNormSq μ f ≤ 2 * ENNReal.ofReal ((∑' j, b j) ^ 2) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration), ∀ j, u j θ ≤ f θ) := by
  let hLp (j : ℕ) := (hu j).choose_spec.1
  choose v hGraph he using fun j =>
    (hasClosedEnergy_iff_closedEnergyHilbertGraph (hLp j)).mp (hu j).choose_spec
  let z (j : ℕ) := ((hLp j).toLp (u j), v j)
  have hnorm (j : ℕ) : ‖z j‖ ≤ b j := by
    have hC := hcost j
    rw [formNormSq, closedEnergy_eq_energyHilbert_norm hclos (hLp j) (hGraph j),
      l2DistanceSq_zero_ofReal_norm (hLp j)] at hC
    have hH : ‖(hLp j).toLp (u j)‖ ≤ b j := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (hb0 j)
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      exact (le_add_of_nonneg_left (by exact bot_le)).trans hC
    have hV : ‖v j‖ ≤ b j := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (hb0 j)
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      exact (le_add_of_nonneg_right (by exact bot_le)).trans hC
    exact max_le hH hV
  have hsum : Summable z := hb.of_norm_bounded hnorm
  have hnormsum : Summable (fun j => ‖z j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hb
  let g := ∑' j, z j
  have hg : ‖g‖ ≤ ∑' j, b j :=
    (norm_tsum_le_tsum_norm hnormsum).trans (hnormsum.tsum_le_tsum hnorm hb)
  have hclosed : g ∈ closedEnergyHilbertGraph μ := by
    apply (isClosed_closedEnergyHilbertGraph μ).mem_of_tendsto hsum.tendsto_sum_tsum_nat
    exact Eventually.of_forall fun N => (closedEnergyHilbertGraph μ).sum_mem fun j _ => hGraph j
  let d := g.1
  have hdGraph : ((Lp.memLp d).toLp (d : Configuration → ℝ), g.2) ∈ closedEnergyHilbertGraph μ := by
    rwa [Lp.toLp_coeFn]
  have hdClosed : ClosedDomain μ (d : Configuration → ℝ) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp d)).mpr ⟨g.2, hdGraph, rfl⟩⟩
  have hR : 0 ≤ ∑' j, b j := tsum_nonneg hb0
  have hdCost : formNormSq μ (d : Configuration → ℝ) ≤ 2 * ENNReal.ofReal ((∑' j, b j) ^ 2) := by
    rw [formNormSq, closedEnergy_eq_energyHilbert_norm hclos (Lp.memLp d) hdGraph,
      l2DistanceSq_zero_ofReal_norm (Lp.memLp d), Lp.toLp_coeFn, two_mul]
    apply add_le_add
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le g).trans hg) 2)
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le g).trans hg) 2)
  have hvalue : Tendsto (fun N => ∑ j ∈ Finset.range N, (hLp j).toLp (u j)) atTop (𝓝 d) := by
    have hh := (continuous_fst.tendsto g).comp hsum.tendsto_sum_tsum_nat
    simpa only [Function.comp_def, Prod.fst_sum, z] using hh
  have hrep : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ j,
      ((hLp j).toLp (u j) : Configuration → ℝ) θ = u j θ :=
    ae_all_iff.mpr fun j => (hLp j).coeFn_toLp
  have hpartial : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ N,
      ((∑ j ∈ Finset.range N, (hLp j).toLp (u j) : Lp ℝ 2 (μ : Measure Configuration)) : Configuration → ℝ) θ =
        ∑ j ∈ Finset.range N, u j θ := by
    apply ae_all_iff.mpr
    intro N
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun j => (hLp j).toLp (u j)), hrep] with θ hθ hθj
    rw [hθ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hθj j
  obtain ⟨ns, hns, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hvalue).exists_seq_tendsto_ae
  have hdom : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ j, u j θ ≤ (d : Configuration → ℝ) θ := by
    filter_upwards [hpoint, hpartial] with θ hθ hθp j
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hθ
    have hlarge : ∀ᶠ n : ℕ in atTop, j < ns n := hns.tendsto_atTop (eventually_gt_atTop j)
    filter_upwards [hlarge] with n hn
    rw [hθp (ns n)]
    exact Finset.single_le_sum (fun i _ => hu0 i θ) (mem_range.mpr hn)
  exact ⟨d, (Lp.stronglyMeasurable d).measurable, hdClosed, hdCost, hdom⟩


                                                                           
                                                                         
theorem capacity_iUnion_eq_zero {μ : Law} (hclos : Closable μ)
    (A : ℕ → Set Configuration) (hA : ∀ n, capacity μ (A n) = 0) :
    capacity μ (⋃ n, A n) = 0 := by
  have hsmall (r : ℝ) (hr : 0 < r) : capacity μ (⋃ n, A n) ≤ 2 * ENNReal.ofReal (r ^ 2) := by
    let b : ℕ → ℝ := fun n => (r / 2) * (1 / 2 : ℝ) ^ n
    have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
    have hb : Summable b :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (r / 2)
    have hbsum : (∑' n, b n) = r := by
      dsimp only [b]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
      ring
    choose O u hO hsub hdom hu01 hadm hcost using fun n =>
      exists_unitClip_test_of_capacity_eq_zero hclos (hA n)
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hbpos n)))
    obtain ⟨f, _, hf, hnorm, hfdom⟩ := exists_nonnegative_closed_series hclos u hdom
      (fun n θ => (hu01 n θ).1) b (fun n => (hbpos n).le) hb (fun n => (hcost n).le)
    have hOpen : IsOpen (⋃ n, O n) := isOpen_iUnion hO
    have hfadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (⋃ n, O n), 1 ≤ f θ := by
      apply (ae_restrict_iff' hOpen.measurableSet).mpr
      have hadm' : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ n, θ ∈ O n → 1 ≤ u n θ :=
        ae_all_iff.mpr fun n => (ae_restrict_iff' (hO n).measurableSet).mp (hadm n)
      filter_upwards [hfdom, hadm'] with θ hθ hθadm hθO
      obtain ⟨n, hn⟩ := mem_iUnion.mp hθO
      exact (hθadm n hn).trans (hθ n)
    calc
      capacity μ (⋃ n, A n) ≤ openCapacity μ (⋃ n, O n) :=
        iInf_le_of_le _ (iInf_le_of_le ⟨hOpen, iUnion_mono hsub⟩ le_rfl)
      _ ≤ formNormSq μ f := iInf_le_of_le f (iInf_le_of_le ⟨hf, hfadm⟩ le_rfl)
      _ ≤ 2 * ENNReal.ofReal (r ^ 2) := by simpa only [hbsum] using hnorm
  have ht : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (2 : ℕ))) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
      (ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (2 : ℕ)))
      (Or.inr (by norm_num))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, mul_zero] using hh
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => hsmall _ (by positivity))) bot_le

/-- A finite union of arbitrary capacity-null sets is capacity-null. -/
theorem capacity_union_eq_zero {μ : Law} (hclos : Closable μ)
    {A B : Set Configuration} (hA : capacity μ A = 0) (hB : capacity μ B = 0) :
    capacity μ (A ∪ B) = 0 := by
  let C : ℕ → Set Configuration := fun n => if n = 0 then A else B
  have hC : ∀ n, capacity μ (C n) = 0 := by intro n; dsimp [C]; split <;> assumption
  have h := capacity_iUnion_eq_zero hclos C hC
  have hsub : A ∪ B ⊆ ⋃ n, C n := by
    intro θ hθ
    rcases hθ with hθ | hθ
    · exact mem_iUnion.mpr ⟨0, by simpa [C] using hθ⟩
    · exact mem_iUnion.mpr ⟨1, by simpa [C] using hθ⟩
  exact le_antisymm ((capacity_mono μ hsub).trans_eq h) bot_le


@[simp] theorem capacity_empty_eq_zero (μ : Law) : capacity μ ∅ = 0 := by
  apply le_antisymm _ bot_le
  have hadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict ∅, 1 ≤ (0 : ℝ) := by simp
  simpa [preEnergy_const, l2DistanceSq] using
    (capacity_le_core_test (μ := μ) isOpen_empty Subset.rfl (isCore_const μ 0) hadm)

/-- The null-union theorem is independent of the chosen countable indexing type. -/
theorem capacity_iUnion_eq_zero_countable {μ : Law} (hclos : Closable μ)
    {ι : Type*} [Countable ι] (A : ι → Set Configuration)
    (hA : ∀ i, capacity μ (A i) = 0) : capacity μ (⋃ i, A i) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · let := hι
    rw [iUnion_of_empty]
    exact capacity_empty_eq_zero μ
  · let := hι
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    rw [← he.iUnion_comp A]
    exact capacity_iUnion_eq_zero hclos (fun n => A (e n)) (fun n => hA (e n))

/-- Capacity-quasi-everywhere statements are preserved under implication. -/
theorem QuasiEverywhere.mono {μ : Law} {p q : Configuration → Prop}
    (hp : QuasiEverywhere μ p) (hpq : ∀ θ, p θ → q θ) : QuasiEverywhere μ q := by
  apply le_antisymm _ bot_le
  exact (capacity_mono μ (show {θ | ¬q θ} ⊆ {θ | ¬p θ} from
    fun θ hθ hpθ => hθ (hpq θ hpθ))).trans_eq hp

/-- Countably many capacity-quasi-everywhere statements hold simultaneously. -/
theorem QuasiEverywhere.forall_countable {μ : Law} (hclos : Closable μ)
    {ι : Type*} [Countable ι] {p : ι → Configuration → Prop}
    (hp : ∀ i, QuasiEverywhere μ (p i)) : QuasiEverywhere μ (fun θ => ∀ i, p i θ) := by
  have heq : {θ | ¬∀ i, p i θ} = ⋃ i, {θ | ¬p i θ} := by ext θ; simp
  change capacity μ {θ | ¬∀ i, p i θ} = 0
  rw [heq]
  exact capacity_iUnion_eq_zero_countable hclos _ hp

/-- Two capacity-quasi-everywhere statements hold simultaneously. -/
theorem QuasiEverywhere.and {μ : Law} (hclos : Closable μ)
    {p q : Configuration → Prop} (hp : QuasiEverywhere μ p) (hq : QuasiEverywhere μ q) :
    QuasiEverywhere μ (fun θ => p θ ∧ q θ) := by
  have heq : {θ | ¬(p θ ∧ q θ)} = {θ | ¬p θ} ∪ {θ | ¬q θ} := by
    ext θ
    simp only [mem_ofPred_eq, mem_union]
    tauto
  change capacity μ {θ | ¬(p θ ∧ q θ)} = 0
  rw [heq]
  exact capacity_union_eq_zero hclos hp hq

end
end CollisionNoncollision
