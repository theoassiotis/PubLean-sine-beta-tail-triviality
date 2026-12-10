module

public import SineBetaMom.PhaseEntranceIncrements
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- A bound on a future event after every adapted hit extends to the first
hit in a countable set of deterministic observation times. -/
theorem measure_union_firstHit_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [LinearOrder ι] [Countable ι]
    {m : ι → MeasurableSpace Ω} (hm : Monotone m) (hM : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    {H : ι → Set Ω} (hH : ∀ i, @MeasurableSet Ω (m i) (H i))
    {B : Set Ω} {c : ℝ≥0∞}
    (hStep : ∀ i A, @MeasurableSet Ω (m i) A → A ⊆ H i → μ (A ∩ B) ≤ c * μ A) :
    μ ((⋃ i, H i) ∩ B) ≤ c := by
  classical
  have hFinite (s : Finset ι) : μ ((⋃ i ∈ s, H i) ∩ B) ≤ c := by
    let E (i : ι) := {ω | ω ∈ H i ∧ ∀ j ∈ s, j < i → ω ∉ H j}
    have hE (i : ι) : @MeasurableSet Ω (m i) (E i) := by
      have hEq : E i = H i \ ⋃ j : ↥(s.filter fun j => j < i), H j := by
        ext ω
        simp [E, Finset.mem_filter, and_imp]
      rw [hEq]
      exact @MeasurableSet.diff Ω (m i) _ _ (hH i)
        (@MeasurableSet.iUnion Ω _ (m i) _ _
          (fun j => hm (Finset.mem_filter.mp j.property).2.le _ (hH j)))
    have hPartition : (⋃ i ∈ s, E i) = ⋃ i ∈ s, H i := by
      apply Subset.antisymm
      · intro ω hω
        obtain ⟨i, hi, hiω⟩ := mem_iUnion₂.mp hω
        exact mem_iUnion₂.mpr ⟨i, hi, hiω.1⟩
      · intro ω hω
        obtain ⟨i, hi, hiω⟩ := mem_iUnion₂.mp hω
        let T := s.filter fun j => ω ∈ H j
        have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hiω⟩⟩
        let j := T.min' hT
        have hj : j ∈ T := T.min'_mem hT
        refine mem_iUnion₂.mpr ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, ?_⟩
        intro k hk hkj hkω
        exact (not_le_of_gt hkj) (T.min'_le k (Finset.mem_filter.mpr ⟨hk, hkω⟩))
    have hDisj : (↑s : Set ι).PairwiseDisjoint E := by
      intro i hi j hj hij
      refine Set.disjoint_left.mpr fun ω hiω hjω => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact hjω.2 i hi h hiω.1
      · exact hiω.2 j hj h hjω.1
    have hSum : ∑ i ∈ s, μ (E i) ≤ 1 := by
      rw [← measure_biUnion_finset hDisj (fun i _ => hM i _ (hE i)), ← measure_univ (μ := μ)]
      exact measure_mono (subset_univ _)
    rw [← hPartition, iUnion_inter]
    simp_rw [iUnion_inter]
    calc
      _ ≤ ∑ i ∈ s, μ (E i ∩ B) := measure_biUnion_finset_le s _
      _ ≤ ∑ i ∈ s, c * μ (E i) :=
        Finset.sum_le_sum fun i _ => hStep i (E i) (hE i) fun _ h => h.1
      _ = c * ∑ i ∈ s, μ (E i) := by rw [Finset.mul_sum]
      _ ≤ c * 1 := by gcongr
      _ = c := mul_one _
  let U (s : Finset ι) := (⋃ i ∈ s, H i) ∩ B
  have hU : Monotone U := by
    intro s t hst ω hω
    obtain ⟨i, hi, hiω⟩ := mem_iUnion₂.mp hω.1
    exact ⟨mem_iUnion₂.mpr ⟨i, hst hi, hiω⟩, hω.2⟩
  have hEq : (⋃ i, H i) ∩ B = ⋃ s, U s := by
    ext ω
    constructor
    · rintro ⟨hω, hB⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨{i}, ⟨mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi⟩, hB⟩⟩
    · intro hω
      obtain ⟨s, hs, hB⟩ := mem_iUnion.mp hω
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hs
      exact ⟨mem_iUnion.mpr ⟨i, hi⟩, hB⟩
  rw [hEq, hU.measure_iUnion]
  exact iSup_le hFinite

private theorem exists_rat_small_between {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hC : Continuous f) (hSign : f a * f b < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo a b ∧ |f q| ≤ ε := by
  have haz : f a ≠ 0 := by intro h; simp [h] at hSign
  have hbz : f b ≠ 0 := by intro h; simp [h] at hSign
  have hZero : ∃ t ∈ Icc a b, f t = 0 := by
    rcases mul_neg_iff.mp hSign with h | h
    · exact intermediate_value_Icc' hab hC.continuousOn ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc hab hC.continuousOn ⟨h.1.le, h.2.le⟩
  obtain ⟨t, ht, hft⟩ := hZero
  have hlt : a < t := lt_of_le_of_ne ht.1 (fun he => haz (he ▸ hft))
  have hgt : t < b := lt_of_le_of_ne ht.2 (fun he => hbz (he ▸ hft))
  have hO : IsOpen (Ioo a b ∩ f ⁻¹' Ioo (-ε) ε) := isOpen_Ioo.inter (isOpen_Ioo.preimage hC)
  have hNonempty : (Ioo a b ∩ f ⁻¹' Ioo (-ε) ε).Nonempty :=
    ⟨t, ⟨hlt, hgt⟩, by simpa only [mem_preimage, hft, mem_Ioo, neg_lt_zero] using And.intro hε hε⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO hNonempty
  exact ⟨q, hq.1, (abs_lt.mpr hq.2).le⟩

/-- A continuous difference cannot change sign if a near-zero value at any
deterministic time makes a later nonzero separation quadratically unlikely
on every event known at that time. -/
theorem ae_phaseDifference_mul_nonneg_of_stability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℝ → MeasurableSpace Ω}
    (hm : Monotone m) (hM : ∀ t, m t ≤ ‹MeasurableSpace Ω›)
    {d : ℝ → Ω → ℝ} (hd : ∀ t, @Measurable Ω ℝ (m t) _ (d t))
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => d t ω))
    {a b C : ℝ} (hab : a ≤ b) (hBound :
      ∀ t ∈ Ioo a b, ∀ (ε r : ℝ), 0 < ε → 0 < r → ∀ A : Set Ω,
        @MeasurableSet Ω (m t) A → A ⊆ {ω | |d t ω| ≤ ε} →
          μ (A ∩ {ω | r ≤ |d b ω|}) ≤ ENNReal.ofReal (C * ε^2 / r^2) * μ A) :
    ∀ᵐ ω ∂μ, 0 ≤ d a ω * d b ω := by
  let ι := {q : ℚ // (q : ℝ) ∈ Ioo a b}
  let time (q : ι) : ℝ := (q.val : ℝ)
  let F (r : ℝ) := {ω | Continuous (fun t => d t ω) ∧ d a ω * d b ω < 0 ∧ r ≤ |d b ω|}
  have hNull (r : ℝ) (hr : 0 < r) : μ (F r) = 0 := by
    have hB (ε : ℝ) (hε : 0 < ε) : μ (F r) ≤ ENNReal.ofReal (C * ε^2 / r^2) := by
      let H (q : ι) := {ω | |d (time q) ω| ≤ ε}
      have hH (q : ι) : @MeasurableSet Ω (m (time q)) (H q) :=
        measurableSet_le (continuous_abs.measurable.comp (hd (time q))) measurable_const
      have ht : Monotone time := fun i j hij => Rat.cast_le.mpr hij
      have hU := measure_union_firstHit_le (μ := μ) (hm.comp ht) (fun i => hM (time i)) hH
        (fun q A hA hSub => hBound (time q) q.property ε r hε hr A hA hSub)
      refine (measure_mono ?_).trans hU
      intro ω hω
      obtain ⟨q, hq, hSmall⟩ := exists_rat_small_between hab hω.1 hω.2.1 hε
      exact ⟨mem_iUnion.mpr ⟨⟨q, hq⟩, hSmall⟩, hω.2.2⟩
    let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hE : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hT : Tendsto (fun n => ENNReal.ofReal (C * (e n)^2 / r^2)) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (hE.pow 2)).div_const (r ^ 2) :
          Tendsto (fun n => C * (e n)^2 / r^2) atTop (𝓝 (C * (0 : ℝ)^2 / r^2)))
      simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div,
        ENNReal.ofReal_zero] using h
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto hT (Eventually.of_forall fun n =>
      hB (e n) (by positivity)))
  have hAvoid : ∀ᵐ ω ∂μ, ∀ q : ℚ, ¬ ω ∈ F (q : ℝ) ∨ (q : ℝ) ≤ 0 := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ)
    · exact (ae_iff.mpr (show μ {ω | ¬¬ω ∈ F (q : ℝ)} = 0 by simpa using hNull q hq)).mono
        fun _ h => Or.inl h
    · exact Eventually.of_forall (fun _ => Or.inr (le_of_not_gt hq))
  filter_upwards [hCont, hAvoid] with ω hc hω
  by_contra! hSign
  have hPos : 0 < |d b ω| := abs_pos.mpr ((mul_neg_iff.mp hSign).elim
    (fun h => h.2.ne) (fun h => h.2.ne'))
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hPos
  exact (hω q).elim (fun h => h ⟨hc, hSign, hqb.le⟩) (not_le_of_gt hq)

end SineBetaMom

end
