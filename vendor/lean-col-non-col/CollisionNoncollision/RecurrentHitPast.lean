module

public import CollisionNoncollision.ClosedTargetApproximation
public import CollisionNoncollision.DeterministicMarkov

/-! Closed-target finite-horizon hits belong to the deterministic past. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section

private theorem recurrent_exists_dense_time_before_of_open_visit (ω : Path) {U : Set State}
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
theorem measurableSet_hitsByTime_past_of_isOpen {O : Set Configuration} (hO : IsOpen O) (T : Time) :
    MeasurableSet[pathFiltration T] (hitsByTime O T) := by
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
      · obtain ⟨n, _, hnT, hn⟩ := recurrent_exists_dense_time_before_of_open_visit ω hU he hω
        exact Or.inr (mem_iUnion.mpr ⟨⟨n, hnT⟩, hn⟩)
    · rintro (hω | hω)
      · exact ⟨T, le_rfl, hω⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hω
        exact ⟨denseSeq Time n.val, n.property.le, hn⟩
  rw [heq]
  exact ((measurable_pathEval_of_le (show T ≤ T from le_rfl)) hm).union
    (MeasurableSet.iUnion fun n => (measurable_pathEval_of_le (show denseSeq Time n.val ≤ T from n.property.le)) hm)

theorem measurableSet_livesThroughTime_past (T : Time) :
    MeasurableSet[pathFiltration T] (livesThroughTime T) := by
  have heq : livesThroughTime T = (fun ω : Path => ω.val T) ⁻¹' range (Sum.inl : Configuration → State) := by
    ext ω
    cases h : ω.val T with
    | inl θ => simp [livesThroughTime, h, cemetery]
    | inr u => cases u; simp [livesThroughTime, h, cemetery]
  rw [heq]
  exact (measurable_pathEval_of_le (show T ≤ T from le_rfl)) measurableSet_range_inl

theorem measurableSet_alive_hitsByTime_closed_past {K : Set Configuration}
    (hK : IsClosed K) (T : Time) :
    MeasurableSet[pathFiltration T] (livesThroughTime T ∩ hitsByTime K T) := by
  rw [livesThroughTime_inter_hitsByTime_closed hK T]
  exact (measurableSet_livesThroughTime_past T).inter (MeasurableSet.iInter fun n =>
    measurableSet_hitsByTime_past_of_isOpen (isOpen_closedTargetNeighborhood K n) T)

end
end CollisionNoncollision
end
