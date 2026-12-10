module

public import CollisionNoncollision.OpenEquilibriumIdentity

/-! Open-hit threshold measurability and the ordinary discounted hitting-time
interpretation. No capacity or equilibrium identity is assumed or concluded. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal Topology

noncomputable section

private theorem exists_dense_open_visit_before (ω : Path) {U : Set State}
    (hU : IsOpen U) {t T : Time} (htT : t < T) (hωt : ω.val t ∈ U) :
    ∃ n : ℕ, t < denseSeq Time n ∧ denseSeq Time n < T ∧ ω.val (denseSeq Time n) ∈ U := by
  have hN : ω.val ⁻¹' U ∈ 𝓝[Ici t] t :=
    (ω.property.1 t).preimage_mem_nhdsWithin (hU.mem_nhds hωt)
  obtain ⟨V, hV, htV, hsub⟩ := mem_nhdsWithin.mp hN
  have htcl : t ∈ closure (Ioo t T) := by rw [closure_Ioo htT.ne]; exact ⟨le_rfl, htT.le⟩
  obtain ⟨s, hsV, hsI⟩ := mem_closure_iff.mp htcl V hV htV
  obtain ⟨n, hnV, hnI⟩ := (denseRange_denseSeq Time).exists_mem_open
    (hV.inter isOpen_Ioo) ⟨s, hsV, hsI⟩
  exact ⟨n, hnI.1, hnI.2, hsub ⟨hnV, hnI.1.le⟩⟩

/-- A positive-horizon open living hit has a dense visit strictly before
the endpoint, using left continuity while alive for an endpoint hit. -/
theorem hitsByTime_open_iff_dense_before {O : Set Configuration} (hO : IsOpen O)
    (ω : Path) {T : Time} (hT : 0 < T) :
    ω ∈ hitsByTime O T ↔ ∃ n : ℕ, denseSeq Time n < T ∧ ω.val (denseSeq Time n) ∈ Sum.inl '' O := by
  have hU : IsOpen (Sum.inl '' O : Set State) := isOpenMap_inl O hO
  constructor
  · rintro ⟨t, ht, hω⟩
    have hbefore : ∃ s : Time, s < T ∧ ω.val s ∈ Sum.inl '' O := by
      rcases ht.eq_or_lt with ht | ht
      · subst t
        have halive : ω.val T ≠ cemetery := by
          obtain ⟨θ, _, hθ⟩ := hω
          rw [← hθ]
          simp [cemetery]
        have hc : ContinuousOn ω.val (Iic T) := ω.property.2.1.mono fun s hs he =>
          halive (ω.property.2.2 s T hs he)
        have hN : ω.val ⁻¹' (Sum.inl '' O) ∈ 𝓝[Iic T] T :=
          (hc T le_rfl).preimage_mem_nhdsWithin (hU.mem_nhds hω)
        obtain ⟨V, hV, hTV, hsub⟩ := mem_nhdsWithin.mp hN
        have htcl : T ∈ closure (Ioo (0 : Time) T) := by
          rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
        obtain ⟨s, hsV, hsI⟩ := mem_closure_iff.mp htcl V hV hTV
        exact ⟨s, hsI.2, hsub ⟨hsV, hsI.2.le⟩⟩
      · exact ⟨t, ht, hω⟩
    obtain ⟨s, hs, hωs⟩ := hbefore
    obtain ⟨n, _, hn, hωn⟩ := exists_dense_open_visit_before ω hU hs hωs
    exact ⟨n, hn, hωn⟩
  · rintro ⟨n, hn, hωn⟩
    exact ⟨_, hn.le, hωn⟩

/-- Strict hitting-time thresholds retain the original infimum over all visits. -/
theorem hittingTime_lt_coe_iff (A : Set Configuration) (ω : Path) (T : Time) :
    hittingTime A ω < (T : WithTop Time) ↔ ∃ s : Time, s < T ∧ ω.val s ∈ Sum.inl '' A := by
  simp only [hittingTime, iInf_lt_iff, WithTop.coe_lt_coe, exists_prop]
  constructor
  · rintro ⟨s, hs, hsT⟩
    exact ⟨s, hsT, hs⟩
  · rintro ⟨s, hsT, hs⟩
    exact ⟨s, hs, hsT⟩

/-- For positive horizons, the exact open-hit event is the strict first-hit threshold. -/
theorem hitsByTime_open_iff_hittingTime_lt {O : Set Configuration} (hO : IsOpen O)
    (ω : Path) {T : Time} (hT : 0 < T) :
    ω ∈ hitsByTime O T ↔ hittingTime O ω < (T : WithTop Time) := by
  constructor
  · intro h
    obtain ⟨n, hn, hωn⟩ := (hitsByTime_open_iff_dense_before hO ω hT).mp h
    exact (hittingTime_lt_coe_iff O ω T).mpr ⟨_, hn, hωn⟩
  · intro h
    obtain ⟨s, hs, hωs⟩ := (hittingTime_lt_coe_iff O ω T).mp h
    exact ⟨s, hs.le, hωs⟩

/-- The positive-horizon open-hit event is jointly measurable in horizon and path. -/
theorem measurableSet_joint_open_hit {O : Set Configuration} (hO : IsOpen O) :
    MeasurableSet {p : ℝ × Path | 0 < p.1 ∧ p.2 ∈ hitsByTime O p.1.toNNReal} := by
  have hm : MeasurableSet (Sum.inl '' O : Set State) := by
    apply measurableSet_sum_iff.mpr
    exact ⟨by rw [preimage_image_eq _ Sum.inl_injective]; exact hO.measurableSet, by simp⟩
  have heq : {p : ℝ × Path | 0 < p.1 ∧ p.2 ∈ hitsByTime O p.1.toNNReal} =
      ⋃ n : ℕ, Ioi ((denseSeq Time n : Time) : ℝ) ×ˢ
        {ω : Path | ω.val (denseSeq Time n) ∈ Sum.inl '' O} := by
    ext ⟨t, ω⟩
    constructor
    · rintro ⟨ht, hω⟩
      have htN : (0 : Time) < t.toNNReal := Real.toNNReal_pos.mpr ht
      obtain ⟨n, hn, hωn⟩ := (hitsByTime_open_iff_dense_before hO ω htN).mp hω
      refine mem_iUnion.mpr ⟨n, ?_, hωn⟩
      change (denseSeq Time n : ℝ) < t
      simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le] using hn
    · intro h
      obtain ⟨n, hn, hωn⟩ := mem_iUnion.mp h
      have ht : 0 < t := (denseSeq Time n).coe_nonneg.trans_lt hn
      refine ⟨ht, ⟨denseSeq Time n, ?_, hωn⟩⟩
      apply le_of_lt
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
      exact hn
  rw [heq]
  exact MeasurableSet.iUnion fun n => measurableSet_Ioi.prod ((measurable_pathEval _) hm)


/-- The usual discounted first-hit value, with zero assigned to infinite hitting time. -/
def discountedHittingTime (A : Set Configuration) (ω : Path) : ℝ≥0∞ :=
  if hittingTime A ω = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-(((hittingTime A ω).untopD (0 : Time) : Time) : ℝ)))

private def openHitWeight (O : Set Configuration) (p : ℝ × Path) : ℝ≥0∞ :=
  {q : ℝ × Path | 0 < q.1 ∧ q.2 ∈ hitsByTime O q.1.toNNReal}.indicator
    (fun q => ENNReal.ofReal (Real.exp (-q.1))) p

private theorem measurable_openHitWeight {O : Set Configuration} (hO : IsOpen O) :
    Measurable (openHitWeight O) :=
  (((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst).ennreal_ofReal).indicator
    (measurableSet_joint_open_hit hO)

private theorem lintegral_exp_neg_tail (a : ℝ) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t))) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi]

private theorem lintegral_openHitWeight {O : Set Configuration} (hO : IsOpen O) (ω : Path) :
    (∫⁻ t in Ioi (0 : ℝ), openHitWeight O (t, ω)) = discountedHittingTime O ω := by
  by_cases hτ : hittingTime O ω = ⊤
  · rw [discountedHittingTime, ite_eq_left hτ]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hno : ω ∉ hitsByTime O t.toNNReal := by
      intro hh
      have hh' := (hitsByTime_open_iff_hittingTime_lt hO ω (Real.toNNReal_pos.mpr ht)).mp hh
      rw [hτ] at hh'
      exact not_top_lt hh'
    simp [openHitWeight, Set.indicator, hno]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hpoint : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), openHitWeight O (t, ω) =
        (Ioi (s : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      have hiff : ω ∈ hitsByTime O t.toNNReal ↔ (s : ℝ) < t := by
        rw [hitsByTime_open_iff_hittingTime_lt hO ω (Real.toNNReal_pos.mpr ht), ← hs,
          WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
      simp only [openHitWeight, Set.indicator, mem_ofPred_eq, ht, true_and, hiff, mem_Ioi]
    rw [lintegral_congr_ae hpoint, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (show Ioi (s : ℝ) ⊆ Ioi (0 : ℝ) from fun t ht => s.coe_nonneg.trans_lt ht),
      lintegral_exp_neg_tail]
    unfold discountedHittingTime
    rw [ite_eq_right hτ, ← hs, WithTop.untopD_coe]

/-- The ordinary discounted first-hit value is measurable for every open target. -/
theorem measurable_discountedHittingTime_of_isOpen {O : Set Configuration} (hO : IsOpen O) :
    Measurable (discountedHittingTime O) := by
  have hm : Measurable (fun ω : Path => ∫⁻ t in Ioi (0 : ℝ), openHitWeight O (t, ω)) :=
    (measurable_openHitWeight hO).lintegral_prod_left'
  simpa only [lintegral_openHitWeight hO] using hm

/-- The layer-cake definition of discounted open hitting is exactly the usual
mixed expectation of `exp(-τ_O)` on finite first-hit paths. This proves no
capacity identity and assumes no additional path-law theorem. -/
theorem mixedDiscountedHitMass_eq_lintegral_discountedHittingTime {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} (hO : IsOpen O) :
    mixedDiscountedHitMass X O =
      ∫⁻ ω, discountedHittingTime O ω ∂((μ : Measure Configuration).bind X.laws) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  let : IsProbabilityMeasure P := isProbabilityMeasure_bind X.laws.aemeasurable
    (Eventually.of_forall fun _ => inferInstance)
  have hFiber (t : ℝ) (ht : 0 < t) :
      (∫⁻ ω, openHitWeight O (t, ω) ∂P) =
        ENNReal.ofReal (Real.exp (-t)) * P (hitsByTime O t.toNNReal) := by
    have heq : (fun ω => openHitWeight O (t, ω)) =
        (hitsByTime O t.toNNReal).indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      funext ω
      simp only [openHitWeight, Set.indicator, mem_ofPred_eq, ht, true_and]
    rw [heq, lintegral_indicator_const (measurableSet_hitsByTime_of_isOpen hO _)]
  calc
    mixedDiscountedHitMass X O = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, openHitWeight O (t, ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hFiber t ht).symm
    _ = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), openHitWeight O (t, ω)) ∂P :=
      lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := P)
        (f := fun t ω => openHitWeight O (t, ω)) (measurable_openHitWeight hO).aemeasurable
    _ = ∫⁻ ω, discountedHittingTime O ω ∂P :=
      lintegral_congr (lintegral_openHitWeight hO)


/-- Open-target unrestricted hitting is measurable on the canonical path space. -/
theorem measurableSet_hits_of_isOpen {O : Set Configuration} (hO : IsOpen O) :
    MeasurableSet (hits O) := by
  rw [hits_eq_iUnion_hitsByTime_nat]
  exact MeasurableSet.iUnion fun n => measurableSet_hitsByTime_of_isOpen hO n

/-- The original first hitting time of an open target is measurable. -/
theorem measurable_hittingTime_of_isOpen {O : Set Configuration} (hO : IsOpen O) :
    Measurable (hittingTime O) := by
  apply measurable_of_Iio
  intro T
  by_cases hT : T = ⊤
  · subst T
    exact measurableSet_hits_of_isOpen hO
  · obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hT
    by_cases hs : s = 0
    · subst s
      have heq : hittingTime O ⁻¹' Iio (0 : WithTop Time) = ∅ := by ext ω; simp
      simpa only [WithTop.coe_zero, heq] using (MeasurableSet.empty : MeasurableSet (∅ : Set Path))
    · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
      have heq : hittingTime O ⁻¹' Iio (s : WithTop Time) = hitsByTime O s := by
        ext ω
        exact (hitsByTime_open_iff_hittingTime_lt hO ω hs0).symm
      rw [heq]
      exact measurableSet_hitsByTime_of_isOpen hO s

end
end CollisionNoncollision
