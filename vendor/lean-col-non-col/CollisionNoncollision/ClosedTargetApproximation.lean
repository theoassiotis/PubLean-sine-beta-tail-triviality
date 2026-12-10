module

public import CollisionNoncollision.HittingMeasurable
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Bounded-horizon approximation of closed configuration targets by
shrinking open distance neighborhoods. Every hit includes time zero. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

local instance : MetrizableSpace Configuration := metrizable_configuration
local instance : MetricSpace Configuration := metrizableSpaceMetric Configuration

/-- The open distance `1/(n+1)` neighborhood in a fixed compatible vague metric.
Extended distance handles the empty target without a special convention. -/
def closedTargetNeighborhood (K : Set Configuration) (n : ℕ) : Set Configuration :=
  {θ | Metric.infEDist θ K < ((n : ℝ≥0∞) + 1)⁻¹}

theorem isOpen_closedTargetNeighborhood (K : Set Configuration) (n : ℕ) :
    IsOpen (closedTargetNeighborhood K n) :=
  isOpen_lt Metric.continuous_infEDist continuous_const

theorem subset_closedTargetNeighborhood (K : Set Configuration) (n : ℕ) :
    K ⊆ closedTargetNeighborhood K n := by
  intro θ hθ
  change Metric.infEDist θ K < _
  rw [Metric.infEDist_zero_of_mem hθ]
  exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, by norm_num⟩)

theorem antitone_closedTargetNeighborhood (K : Set Configuration) :
    Antitone (closedTargetNeighborhood K) := by
  intro m n hmn θ hθ
  change Metric.infEDist θ K < ((m : ℝ≥0∞) + 1)⁻¹
  have hcast : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hmn
  have hplus : (m : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) + 1 := add_le_add hcast le_rfl
  exact (show Metric.infEDist θ K < ((n : ℝ≥0∞) + 1)⁻¹ from hθ).trans_le
    (ENNReal.inv_le_inv.mpr hplus)

                                                                               
def hitsByTime (A : Set Configuration) (T : Time) : Set Path :=
  {ω | ∃ t : Time, t ≤ T ∧ ω.val t ∈ Sum.inl '' A}

theorem hitsByTime_mono {A B : Set Configuration} (hAB : A ⊆ B) (T : Time) :
    hitsByTime A T ⊆ hitsByTime B T := by
  rintro ω ⟨t, ht, θ, hθ, he⟩
  exact ⟨t, ht, θ, hAB hθ, he⟩

theorem hitsByTime_subset_hits (A : Set Configuration) (T : Time) :
    hitsByTime A T ⊆ hits A := by
  rintro ω ⟨t, _, θ, hθ, he⟩
  exact (mem_hits_iff A ω).mpr ⟨t, θ, hθ, he.symm⟩

/-- Integer horizons exhaust precisely the original time-zero-inclusive hit event. -/
theorem hits_eq_iUnion_hitsByTime_nat (A : Set Configuration) :
    hits A = ⋃ n : ℕ, hitsByTime A (n : Time) := by
  ext ω
  constructor
  · intro hω
    obtain ⟨t, θ, hθ, he⟩ := (mem_hits_iff A ω).mp hω
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n, t, hn, θ, hθ, he.symm⟩
  · intro hω
    obtain ⟨n, hn⟩ := mem_iUnion.mp hω
    exact hitsByTime_subset_hits A n hn

private def targetStateDistance (K : Set Configuration) : State → ℝ≥0∞ :=
  Sum.elim (fun θ => Metric.infEDist θ K) (fun _ => ⊤)

private theorem continuous_targetStateDistance (K : Set Configuration) :
    Continuous (targetStateDistance K) :=
  continuous_sum_dom.mpr ⟨Metric.continuous_infEDist, continuous_const⟩

private theorem targetStateDistance_eq_zero_iff {K : Set Configuration} (hK : IsClosed K)
    (s : State) : targetStateDistance K s = 0 ↔ s ∈ Sum.inl '' K := by
  cases s with
  | inl θ => simpa [targetStateDistance] using (Metric.mem_iff_infEDist_zero_of_closed hK (x := θ)).symm
  | inr u => simp [targetStateDistance]

/-- For a path alive throughout the compact horizon, hitting a closed target
by `T` is equivalent to hitting every shrinking open neighborhood by `T`. -/
theorem hitsByTime_closed_iff_forall_neighborhood {K : Set Configuration} (hK : IsClosed K)
    (ω : Path) (T : Time) (halive : ∀ t : Time, t ≤ T → ω.val t ≠ cemetery) :
    ω ∈ hitsByTime K T ↔ ∀ n : ℕ, ω ∈ hitsByTime (closedTargetNeighborhood K n) T := by
  constructor
  · rintro ⟨t, ht, θ, hθ, he⟩ n
    exact ⟨t, ht, θ, subset_closedTargetNeighborhood K n hθ, he⟩
  · intro h
    have hc : ContinuousOn (fun t : Time => targetStateDistance K (ω.val t)) (Iic T) :=
      (continuous_targetStateDistance K).comp_continuousOn
        (ω.property.2.1.mono fun t ht => halive t ht)
    have hcompact : IsCompact (Iic T) := by
      simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc ⊥ T))
    obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn ⟨0, show (0 : Time) ≤ T from bot_le⟩ hc
    have hz : targetStateDistance K (ω.val t) = 0 := by
      by_contra hn
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hn
      obtain ⟨s, hs, θ, hθ, he⟩ := h n
      have hinv : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr le_self_add
      have hd : targetStateDistance K (ω.val s) < (n : ℝ≥0∞)⁻¹ := by
        rw [← he]
        exact hθ.trans_le hinv
      exact (not_lt_of_ge (hmin hs)) (hd.trans hn)
    exact ⟨t, ht, (targetStateDistance_eq_zero_iff hK _).mp hz⟩

private theorem exists_dense_time_before_of_open_visit (ω : Path) {U : Set State}
    (hU : IsOpen U) {t T : Time} (htT : t < T) (hωt : ω.val t ∈ U) :
    ∃ n : ℕ, t < denseSeq Time n ∧ denseSeq Time n < T ∧ ω.val (denseSeq Time n) ∈ U := by
  have hN : ω.val ⁻¹' U ∈ 𝓝[Ici t] t :=
    (ω.property.1 t).preimage_mem_nhdsWithin (hU.mem_nhds hωt)
  obtain ⟨V, hV, htV, hsub⟩ := mem_nhdsWithin.mp hN
  have htcl : t ∈ closure (Ioo t T) := by
    rw [closure_Ioo htT.ne]
    exact ⟨le_rfl, htT.le⟩
  obtain ⟨s, hsV, hsI⟩ := mem_closure_iff.mp htcl V hV htV
  obtain ⟨n, hnV, hnI⟩ := (denseRange_denseSeq Time).exists_mem_open
    (hV.inter isOpen_Ioo) ⟨s, hsV, hsI⟩
  exact ⟨n, hnI.1, hnI.2, hsub ⟨hnV, hnI.1.le⟩⟩

/-- Open finite-horizon hits are measurable: visits before the endpoint
are seen at countably many dense times, and the endpoint is included separately. -/
theorem measurableSet_hitsByTime_of_isOpen {O : Set Configuration} (hO : IsOpen O) (T : Time) :
    MeasurableSet (hitsByTime O T) := by
  have hU : IsOpen (Sum.inl '' O : Set State) := isOpenMap_inl O hO
  have hm : MeasurableSet (Sum.inl '' O : Set State) := by
    apply measurableSet_sum_iff.mpr
    exact ⟨by rw [preimage_image_eq _ Sum.inl_injective]; exact hO.measurableSet, by simp⟩
  have heq : hitsByTime O T = {ω : Path | ω.val T ∈ Sum.inl '' O} ∪
      ⋃ n : {n : ℕ // denseSeq Time n < T}, {ω : Path | ω.val (denseSeq Time n.val) ∈ Sum.inl '' O} := by
    ext ω
    constructor
    · rintro ⟨t, ht, hω⟩
      rcases ht.eq_or_lt with he | he
      · exact Or.inl (he ▸ hω)
      · obtain ⟨n, _, hnT, hn⟩ := exists_dense_time_before_of_open_visit ω hU he hω
        exact Or.inr (mem_iUnion.mpr ⟨⟨n, hnT⟩, hn⟩)
    · rintro (hω | hω)
      · exact ⟨T, le_rfl, hω⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hω
        exact ⟨denseSeq Time n.val, n.property.le, hn⟩
  rw [heq]
  exact ((measurable_pathEval T) hm).union
    (MeasurableSet.iUnion fun n => (measurable_pathEval (denseSeq Time n.val)) hm)

/-- By absorption, being alive at the endpoint is equivalent to living
throughout the bounded horizon. -/
def livesThroughTime (T : Time) : Set Path := {ω | ω.val T ≠ cemetery}

theorem mem_livesThroughTime_iff (ω : Path) (T : Time) :
    ω ∈ livesThroughTime T ↔ ∀ t : Time, t ≤ T → ω.val t ≠ cemetery := by
  refine ⟨fun h t ht hc => h (ω.property.2.2 t T ht hc), fun h => h T le_rfl⟩

theorem measurableSet_livesThroughTime (T : Time) : MeasurableSet (livesThroughTime T) := by
  have heq : livesThroughTime T = (fun ω : Path => ω.val T) ⁻¹' range (Sum.inl : Configuration → State) := by
    ext ω
    cases h : ω.val T with
    | inl θ => simp [livesThroughTime, h, cemetery]
    | inr u => cases u; simp [livesThroughTime, h, cemetery]
  rw [heq]
  exact (measurable_pathEval T) measurableSet_range_inl

/-- The closed-hit event restricted to paths alive through the horizon is
exactly a countable intersection of open-neighborhood hit events. -/
theorem livesThroughTime_inter_hitsByTime_closed {K : Set Configuration} (hK : IsClosed K) (T : Time) :
    livesThroughTime T ∩ hitsByTime K T =
      livesThroughTime T ∩ ⋂ n : ℕ, hitsByTime (closedTargetNeighborhood K n) T := by
  ext ω
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hl, hh⟩
    exact ⟨hl, (hitsByTime_closed_iff_forall_neighborhood hK ω T
      ((mem_livesThroughTime_iff ω T).mp hl)).mp hh⟩
  · rintro ⟨hl, hh⟩
    exact ⟨hl, (hitsByTime_closed_iff_forall_neighborhood hK ω T
      ((mem_livesThroughTime_iff ω T).mp hl)).mpr hh⟩

theorem measurableSet_livesThroughTime_inter_hitsByTime_closed {K : Set Configuration}
    (hK : IsClosed K) (T : Time) : MeasurableSet (livesThroughTime T ∩ hitsByTime K T) := by
  rw [livesThroughTime_inter_hitsByTime_closed hK T]
  exact (measurableSet_livesThroughTime T).inter (MeasurableSet.iInter fun n =>
    measurableSet_hitsByTime_of_isOpen (isOpen_closedTargetNeighborhood K n) T)

/-- Closed finite-horizon hit events are measurable even for paths killed
before the horizon. A hit before the endpoint has a later alive dense time. -/
theorem measurableSet_hitsByTime_of_isClosed {K : Set Configuration} (hK : IsClosed K) (T : Time) :
    MeasurableSet (hitsByTime K T) := by
  have hm : MeasurableSet (Sum.inl '' K : Set State) := by
    apply measurableSet_sum_iff.mpr
    exact ⟨by rw [preimage_image_eq _ Sum.inl_injective]; exact hK.measurableSet, by simp⟩
  have heq : hitsByTime K T = {ω : Path | ω.val T ∈ Sum.inl '' K} ∪
      ⋃ n : {n : ℕ // denseSeq Time n < T},
        livesThroughTime (denseSeq Time n.val) ∩ hitsByTime K (denseSeq Time n.val) := by
    ext ω
    constructor
    · rintro ⟨t, ht, hω⟩
      rcases ht.eq_or_lt with he | he
      · exact Or.inl (he ▸ hω)
      · have halive : ω.val t ∈ range (Sum.inl : Configuration → State) := by
          obtain ⟨θ, _, hθ⟩ := hω
          exact ⟨θ, hθ⟩
        obtain ⟨n, htn, hnT, hn⟩ := exists_dense_time_before_of_open_visit ω isOpen_range_inl he halive
        have hnAlive : ω ∈ livesThroughTime (denseSeq Time n) := by
          obtain ⟨θ, hθ⟩ := hn
          simp [livesThroughTime, ← hθ, cemetery]
        exact Or.inr (mem_iUnion.mpr ⟨⟨n, hnT⟩, hnAlive, t, htn.le, hω⟩)
    · rintro (hω | hω)
      · exact ⟨T, le_rfl, hω⟩
      · obtain ⟨n, _, t, ht, hω⟩ := mem_iUnion.mp hω
        exact ⟨t, ht.trans n.property.le, hω⟩
  rw [heq]
  exact ((measurable_pathEval T) hm).union (MeasurableSet.iUnion fun n =>
    measurableSet_livesThroughTime_inter_hitsByTime_closed hK (denseSeq Time n.val))

end
end CollisionNoncollision
