module

public import CollisionNoncollision.RationalStateLimits
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! If left and right rational limits coincide and the given rational values
are their right traces, the original trajectory is uniformly continuous on
each bounded interval. -/

@[expose] public section

namespace CollisionNoncollision

open Filter Set TopologicalSpace
open scoped NNReal Topology

noncomputable section

private theorem rationalFull_tendsto_of_stateLimits {E : Type*} [TopologicalSpace E] [T2Space E]
    {ω : ℚ≥0 → E} (hω : HasRationalStateLimits ω) (hTrace : RationalTraceAgrees ω)
    (hJumps : RationalHasNoJumps ω) (t : ℝ) (ht : 0 ≤ t) :
    ∃ x : E, Tendsto ω (comap rationalRealClock (𝓝 t)) (𝓝 x) := by
  obtain ⟨x, hx⟩ := hω.1 t ht
  have hTimeTrace (q : ℚ≥0) (hq : rationalRealClock q = t) : ω q = x := by
    let : NeBot (rationalRight t) := rationalRight_neBot ht
    exact tendsto_nhds_unique (hq ▸ hTrace q) hx
  have hRight := tendsto_rationalTrace_closedRight_of_right_limit hx hTimeTrace
  refine ⟨x, ?_⟩
  change Tendsto ω (comap rationalRealClock (𝓝[≥] t)) (𝓝 x) at hRight
  have hSplit : comap rationalRealClock (𝓝 t) =
      rationalLeft t ⊔ comap rationalRealClock (𝓝[≥] t) := by
    rw [rationalLeft, ← comap_sup, ← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
  rw [hSplit]
  apply Tendsto.sup _ hRight
  rcases eq_or_lt_of_le ht with h0 | h0
  · subst t
    have hEmpty : rationalRealClock ⁻¹' Iio 0 = ∅ := by
      ext q
      exact iff_false_intro fun h => (NNRat.cast_nonneg (α := ℝ) q).not_gt h
    rw [rationalLeft, nhdsWithin, comap_inf, comap_principal, hEmpty, principal_empty, inf_bot_eq]
    exact tendsto_bot
  · obtain ⟨y, hy⟩ := hω.2 t h0
    rwa [hJumps t h0 y x hy hx] at hy

private theorem rationalNNReal_denseRange : DenseRange rationalNNReal := by
  intro t
  refine mem_closure_of_tendsto (tendsto_rationalTimeApproximation t) ?_
  exact Eventually.of_forall fun n => mem_range_self (rationalTimeApproximation t n)

theorem exists_continuous_of_rational_noJumps {E : Type*} [MetricSpace E]
    {ω : ℚ≥0 → E} (hω : HasRationalStateLimits ω) (hTrace : RationalTraceAgrees ω)
    (hJumps : RationalHasNoJumps ω) :
    ∃ u : ℝ≥0 → E, Continuous u ∧ ∀ q : ℚ≥0, u (rationalNNReal q) = ω q := by
  let : TopologicalSpace ℚ≥0 := TopologicalSpace.induced rationalNNReal inferInstance
  have hi : IsDenseInducing rationalNNReal := ⟨⟨rfl⟩, rationalNNReal_denseRange⟩
  have hc (t : ℝ≥0) : comap rationalNNReal (𝓝 t) = comap rationalRealClock (𝓝 (t : ℝ)) := by
    have hInd : Topology.IsInducing ((↑) : ℝ≥0 → ℝ) := ⟨rfl⟩
    rw [hInd.nhds_eq_comap t, comap_comap]
    rfl
  have hLim (t : ℝ≥0) : ∃ x, Tendsto ω (comap rationalNNReal (𝓝 t)) (𝓝 x) := by
    rw [hc]
    exact rationalFull_tendsto_of_stateLimits hω hTrace hJumps t t.coe_nonneg
  refine ⟨hi.extend ω, hi.continuous_extend hLim, fun q => ?_⟩
  obtain ⟨x, hx⟩ := hLim (rationalNNReal q)
  rw [hi.extend_eq_of_tendsto hx]
  let : NeBot (rationalRight (rationalRealClock q)) := rationalRight_neBot (NNRat.cast_nonneg q)
  have hCut : rationalRight (rationalRealClock q) ≤ comap rationalNNReal (𝓝 (rationalNNReal q)) := by
    rw [hc]
    exact comap_mono nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hx.mono_left hCut) (hTrace q)

theorem isContinuousRationalTrajectory_of_noJumps {E : Type*} [MetricSpace E]
    {F : ℕ → Set E} {ω : ℚ≥0 → E}
    (hF : ∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k)
    (hω : HasRationalStateLimits ω) (hTrace : RationalTraceAgrees ω)
    (hJumps : RationalHasNoJumps ω) : IsContinuousRationalTrajectory F ω := by
  refine ⟨hF, fun m i => ?_⟩
  obtain ⟨u, hu, hVal⟩ := exists_continuous_of_rational_noJumps hω hTrace hJumps
  have hCompact : IsCompact (Iic (m : ℝ≥0)) := by
    simpa only [Icc_bot] using isCompact_Icc (a := (⊥ : ℝ≥0)) (b := (m : ℝ≥0))
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hu.continuousOn) (rationalMesh i) (rationalMesh_pos i)
  obtain ⟨j, hj⟩ := exists_rationalMesh_lt hd
  refine ⟨j, fun p q hp hq hpq => ?_⟩
  rw [← hVal p, ← hVal q]
  exact hδ (rationalNNReal p) hp (rationalNNReal q) hq (hpq.trans hj)

end

end CollisionNoncollision

end
