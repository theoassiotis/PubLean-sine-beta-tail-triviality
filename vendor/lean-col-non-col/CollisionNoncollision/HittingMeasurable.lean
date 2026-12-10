module

public import CollisionNoncollision.ConfigurationTopology
public import CollisionNoncollision.Diffusion
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Measurability of hitting on the canonical path space of §1.2. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal Topology

noncomputable section

                                                                 
theorem metrizable_configuration : MetrizableSpace Configuration := by
  let _ : T2Space Configuration := SineBetaDLR.Configuration.vague_t2Space
  have h : IsInducing SineBetaDLR.Configuration.countCoordinates :=
    ⟨SineBetaDLR.Configuration.vagueTopology_eq_induced_countCoordinates⟩
  exact IsEmbedding.metrizableSpace ⟨h, h.injective⟩

theorem measurable_pathEval (t : Time) : Measurable (fun ω : Path => ω.val t) :=
  (measurable_pi_apply t).comp (comap_measurable (fun ω : Path => ω.val))

private theorem alive_iff_mem_range (s : State) : s ≠ cemetery ↔ s ∈ range Sum.inl := by
  cases s with
  | inl θ => simp [cemetery]
  | inr u => cases u; simp [cemetery]

private theorem exists_alive_horizon (ω : Path) (t : Time) (ht : ω.val t ≠ cemetery) :
    ∃ i : ℕ, t < denseSeq Time i ∧ ω.val (denseSeq Time i) ≠ cemetery := by
  have htR := (alive_iff_mem_range _).mp ht
  have hN : ω.val ⁻¹' range Sum.inl ∈ 𝓝[Ici t] t :=
    (ω.property.1 t).preimage_mem_nhdsWithin (isOpen_range_inl.mem_nhds htR)
  obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp hN
  have htc : t ∈ closure (Ioi t) := by rw [closure_Ioi]; exact self_mem_Ici
  have hne : (U ∩ Ioi t).Nonempty := by
    obtain ⟨x, hx₁, hx₂⟩ := mem_closure_iff.mp htc U hU htU
    exact ⟨x, hx₁, hx₂⟩
  obtain ⟨i, hiU, hit⟩ := (denseRange_denseSeq Time).exists_mem_open (hU.inter isOpen_Ioi) hne
  exact ⟨i, hit, (alive_iff_mem_range _).mpr (hsub ⟨hiU, hit.le⟩)⟩

/-- For a closed set, finite hitting can be tested using countably many path evaluations.
On every compact interval ending at an alive state, the distance to the set attains its minimum. -/
theorem measurableSet_hits_of_isClosed {A : Set Configuration} (hA : IsClosed A) :
    MeasurableSet (hits A) := by
  let _ : MetrizableSpace Configuration := metrizable_configuration
  let _ : MetricSpace Configuration := metrizableSpaceMetric Configuration
  let d : State → ℝ≥0∞ := Sum.elim (fun θ => Metric.infEDist θ A) (fun _ => ⊤)
  have hd : Continuous d :=
    continuous_sum_dom.mpr ⟨Metric.continuous_infEDist, continuous_const⟩
  have hdm : Measurable d :=
    measurable_fun_sum Metric.continuous_infEDist.measurable measurable_const
  have hd0 (s : State) : d s = 0 ↔ s ∈ Sum.inl '' A := by
    cases s with
    | inl θ => simpa [d] using (Metric.mem_iff_infEDist_zero_of_closed hA (x := θ)).symm
    | inr u => simp [d]
  let q : ℕ → Time := denseSeq Time
  let _ (T : Time) : Nonempty (Iic T) := ⟨⟨0, show (0 : Time) ≤ T from bot_le⟩⟩
  let p (i k : ℕ) : Iic (q i) := denseSeq (Iic (q i)) k
  have hcompact (ω : Path) (i : ℕ) (hi : ω.val (q i) ≠ cemetery) :
      ContinuousOn (d ∘ ω.val) (Iic (q i)) :=
    hd.comp_continuousOn (ω.property.2.1.mono fun _ ht he =>
      hi (ω.property.2.2 _ _ ht he))
  have htest (ω : Path) (i : ℕ) (hi : ω.val (q i) ≠ cemetery) :
      (∃ t ∈ Iic (q i), d (ω.val t) = 0) ↔
        ∀ n : ℕ, ∃ k : ℕ, d (ω.val (p i k).val) < (n : ℝ≥0∞)⁻¹ := by
    constructor
    · rintro ⟨t, ht, hz⟩ n
      have hc : Continuous (fun v : Iic (q i) => d (ω.val v.val)) :=
        continuousOn_iff_continuous_domRestrict.mp (hcompact ω i hi)
      have hO : IsOpen {v : Iic (q i) | d (ω.val v.val) < (n : ℝ≥0∞)⁻¹} :=
        isOpen_lt hc continuous_const
      have hnz : 0 < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
      exact (denseRange_denseSeq (Iic (q i))).exists_mem_open hO
        ⟨⟨t, ht⟩, by simp [hz, hnz]⟩
    · intro h
      have hInterval : IsCompact (Iic (q i)) := by
        simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc ⊥ (q i)))
      obtain ⟨t, ht, hmin⟩ := hInterval.exists_isMinOn
        ⟨0, show (0 : Time) ≤ q i from bot_le⟩ (hcompact ω i hi)
      refine ⟨t, ht, ?_⟩
      by_contra hn
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hn
      obtain ⟨k, hk⟩ := h n
      exact (not_lt_of_ge (hmin (p i k).property)) (hk.trans hn)
  have hEq : hits A = ⋃ i : ℕ,
      {ω : Path | ω.val (q i) ≠ cemetery} ∩
        ⋂ n : ℕ, ⋃ k : ℕ, {ω : Path | d (ω.val (p i k).val) < (n : ℝ≥0∞)⁻¹} := by
    ext ω
    constructor
    · intro h
      obtain ⟨t, θ, hθ, hω⟩ := (mem_hits_iff A ω).mp h
      have halt : ω.val t ≠ cemetery := by simp [hω, cemetery]
      obtain ⟨i, hti, hi⟩ := exists_alive_horizon ω t halt
      refine mem_iUnion.mpr ⟨i, hi, mem_iInter.mpr fun n => ?_⟩
      obtain ⟨k, hk⟩ := (htest ω i hi).mp ⟨t, hti.le, (hd0 _).mpr ⟨θ, hθ, hω.symm⟩⟩ n
      exact mem_iUnion.mpr ⟨k, hk⟩
    · intro h
      obtain ⟨i, hi, H⟩ := mem_iUnion.mp h
      obtain ⟨t, _, ht⟩ := (htest ω i hi).mpr fun n => mem_iUnion.mp (mem_iInter.mp H n)
      obtain ⟨θ, hθ, hω⟩ := (hd0 _).mp ht
      exact (mem_hits_iff A ω).mpr ⟨t, θ, hθ, hω.symm⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun i => ?_
  have hAlive : MeasurableSet {ω : Path | ω.val (q i) ≠ cemetery} := by
    simp_rw [alive_iff_mem_range]
    exact (measurable_pathEval _) measurableSet_range_inl
  exact hAlive.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt (hdm.comp (measurable_pathEval _)) measurable_const)

theorem measurableSet_hits_collision : MeasurableSet (hits collision) := by
  let A (n : ℕ) : Set Configuration := {θ | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ θ.measure {x}}
  have hEq : hits collision = ⋃ n, hits (A n) := by
    ext ω
    simp only [mem_iUnion, mem_hits_iff, collision_eq_iUnion_closed]
    constructor
    · rintro ⟨t, θ, ⟨n, h⟩, he⟩
      exact ⟨n, t, θ, h, he⟩
    · rintro ⟨n, t, θ, h, he⟩
      exact ⟨t, θ, ⟨n, h⟩, he⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ => measurableSet_hits_of_isClosed
    (isClosed_collision_in_compact isCompact_Icc)

/-- The path-law mixture at the measurable collision event. -/
theorem mixedHitProbability_collision_eq_lintegral {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) :
    mixedHitProbability X collision =
      ∫⁻ γ, hitProbability X collision γ ∂(μ : Measure Configuration) := by
  exact Measure.bind_apply measurableSet_hits_collision X.laws.measurable.aemeasurable

end

end CollisionNoncollision

end
