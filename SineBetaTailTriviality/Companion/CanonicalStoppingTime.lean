module

public import SineBetaTailTriviality.Companion.CanonicalPathMap
public import CollisionNoncollision.PathSkeleton
import Mathlib.Tactic

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set SineBetaTailTriviality
open scoped NNReal Topology

noncomputable section

private theorem tailPastSigma_le (t : Time) :
    pastSigma t ≤ (inferInstance : MeasurableSpace ConfigurationPath) :=
  iSup_le fun s => (measurable_configurationPath_at s.val).comap_le

private theorem tailPast_mem_iff_of_agree {t : Time}
    {A : Set ConfigurationPath} (hA : @MeasurableSet ConfigurationPath (pastSigma t) A)
    {w v : ConfigurationPath} (hAgree : ∀ s ≤ t, w.at s = v.at s) : w ∈ A ↔ v ∈ A := by
  let coord (u : ConfigurationPath) (s : Iic t) := u.at s.val
  have hσ : pastSigma t = MeasurableSpace.comap coord inferInstance := by
    rw [pastSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, coord]
  rw [hσ, MeasurableSpace.measurableSet_comap] at hA
  obtain ⟨B, _, rfl⟩ := hA
  have he : coord w = coord v := funext fun s => hAgree s.val s.property
  change coord w ∈ B ↔ coord v ∈ B
  rw [he]

private theorem alive_of_le {ω : Path} {s t : Time} (hst : s ≤ t)
    (ht : ω.val t ≠ cemetery) : ω.val s ≠ cemetery :=
  fun hs => ht (ω.property.2.2 s t hst hs)

private theorem prefix_agrees {ω : Path} {s t : Time} (hst : s ≤ t)
    (hAlive : ω.val t ≠ cemetery) :
    ∀ u ≤ s, (canonicalPrefixToTail s ω).at u = (canonicalPrefixToTail t ω).at u := by
  intro u hu
  rw [canonicalPrefixToTail_at s ω (alive_of_le hst hAlive),
    canonicalPrefixToTail_at t ω hAlive, min_eq_left hu, min_eq_left (hu.trans hst)]

private theorem prefix_agrees_full (ω : Path) (hAlive : ∀ t : Time, ω.val t ≠ cemetery) (s : Time) :
    ∀ u ≤ s, (canonicalPrefixToTail s ω).at u = (canonicalPathToTail ω).at u := by
  intro u hu
  rw [canonicalPrefixToTail_at s ω (hAlive s), canonicalPathToTail_at ω hAlive, min_eq_left hu]

private theorem exists_later_alive {ω : Path} {s : Time} (hs : ω.val s ≠ cemetery) :
    ∃ t : Time, s < t ∧ ω.val t ≠ cemetery := by
  have hOpen : IsOpen {z : State | z ≠ cemetery} := by
    rw [show {z : State | z ≠ cemetery} = ( {cemetery} : Set State)ᶜ from rfl]
    exact isClosed_singleton.isOpen_compl
  have hn : (fun t => ω.val t) ⁻¹' {z | z ≠ cemetery} ∈ 𝓝[Ici s] s :=
    ω.property.1 s (hOpen.mem_nhds hs)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let step : Time := ⟨ε / 2, by positivity⟩
  let t := s + step
  have ht : s < t := by
    have hStep : 0 < step := by
      change (0 : ℝ) < ε / 2
      positivity
    exact lt_add_of_pos_right _ hStep
  refine ⟨t, ht, hBall ⟨?_, ht.le⟩⟩
  rw [Metric.mem_ball]
  change dist (t : ℝ) (s : ℝ) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ht.le))]
  have htReal : (t : ℝ) = (s : ℝ) + ε / 2 := rfl
  rw [htReal]
  linarith

private theorem exists_rationalTime_between {s t : Time} (h : s < t) :
    ∃ q : ℚ, s < rationalTime q ∧ rationalTime q < t := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (s : ℝ) < t by exact_mod_cast h)
  have hq₀ : (0 : ℝ) ≤ q := (NNReal.coe_nonneg s).trans hq₁.le
  refine ⟨q, ?_, ?_⟩
  · change s < (q : ℝ).toNNReal
    exact (Real.lt_toNNReal_iff_coe_lt).2 hq₁
  · change (q : ℝ).toNNReal < t
    exact_mod_cast (show ((q : ℝ).toNNReal : ℝ) < (t : ℝ) by rwa [Real.coe_toNNReal _ hq₀])

/-- The histories where the rule has stopped by time `t`: cemetery has
been reached, or the original rule has stopped on the living prefix. -/
private def canonicalStopBy (σ : ConfigurationPath → Time) (t : Time) : Set Path :=
  {ω | ¬ ω.val t ≠ cemetery} ∪ (canonicalPrefixToTail t) ⁻¹' {w | σ w ≤ t}

private theorem measurableSet_canonicalStopBy {σ : ConfigurationPath → Time}
    (hσ : IsBoundedStoppingTime σ) (t : Time) :
    @MeasurableSet Path (pathFiltration t) (canonicalStopBy σ t) :=
  (measurableSet_past_coordinate le_rfl (t := t) measurableSet_liveState).compl.union
    (measurable_canonicalPrefixToTail t (tailPastSigma_le t _ (hσ.2 t)))

private def canonicalStop (σ : ConfigurationPath → Time) (ω : Path) : Time :=
  sInf {t | ω ∈ canonicalStopBy σ t}

private theorem canonicalStop_le_iff {σ : ConfigurationPath → Time}
    (hσ : IsBoundedStoppingTime σ) (ω : Path) (t : Time) :
    canonicalStop σ ω ≤ t ↔ ω ∈ canonicalStopBy σ t := by
  have hBdd : BddBelow {s | ω ∈ canonicalStopBy σ s} :=
    ⟨0, fun _ _ => zero_le⟩
  constructor
  · intro hStop
    by_contra ht
    have hAlive : ω.val t ≠ cemetery := by
      by_contra hDead
      exact ht (Or.inl fun h => h hDead)
    obtain ⟨T, hT, hAliveT⟩ := exists_later_alive hAlive
    have htPrefix : t < σ (canonicalPrefixToTail t ω) :=
      lt_of_not_ge (fun hv => ht (Or.inr hv))
    have htLong : t < σ (canonicalPrefixToTail T ω) := by
      apply lt_of_not_ge
      intro hv
      exact (not_le_of_gt htPrefix)
        ((tailPast_mem_iff_of_agree (hσ.2 t) (prefix_agrees hT.le hAliveT)).2 hv)
    let r := min T (σ (canonicalPrefixToTail T ω))
    have hr : t < r := lt_min hT htLong
    have hNE : {s | ω ∈ canonicalStopBy σ s}.Nonempty := by
      obtain ⟨M, hM⟩ := hσ.1
      exact ⟨M, Or.inr (hM _)⟩
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hNE (hStop.trans_lt hr)
    have hsT : s ≤ T := (hslt.trans_le (min_le_left _ _)).le
    have hsShort : σ (canonicalPrefixToTail s ω) ≤ s :=
      hs.resolve_left (not_not_intro (alive_of_le hsT hAliveT))
    have hsLong : σ (canonicalPrefixToTail T ω) ≤ s :=
      (tailPast_mem_iff_of_agree (hσ.2 s) (prefix_agrees hsT hAliveT)).1 hsShort
    exact (not_lt_of_ge hsLong) (hslt.trans_le (min_le_right _ _))
  · exact fun hm => csInf_le hBdd hm

private def canonicalStoppedSection (σ : ConfigurationPath → Time)
    (A : Set ConfigurationPath) (t : Time) : Set Path :=
  {ω | ω.val t ≠ cemetery} ∩ (canonicalPrefixToTail t) ⁻¹' ({w | σ w ≤ t} ∩ A)

private theorem measurableSet_canonicalStoppedSection {σ : ConfigurationPath → Time}
    {A : Set ConfigurationPath}
    (hA : ∀ t, @MeasurableSet ConfigurationPath (pastSigma t) ({w | σ w ≤ t} ∩ A))
    (t : Time) :
    @MeasurableSet Path (pathFiltration t) (canonicalStoppedSection σ A t) :=
  (measurableSet_past_coordinate le_rfl (t := t) measurableSet_liveState).inter
    (measurable_canonicalPrefixToTail t (tailPastSigma_le t _ (hA t)))

private def canonicalStoppedEvent (σ : ConfigurationPath → Time)
    (A : Set ConfigurationPath) : Set Path :=
  ⋃ q : ℚ, canonicalStoppedSection σ A (rationalTime q)

private theorem mem_canonicalStoppedEvent_of_section {σ : ConfigurationPath → Time}
    {A : Set ConfigurationPath}
    (hA : ∀ t, @MeasurableSet ConfigurationPath (pastSigma t) ({w | σ w ≤ t} ∩ A))
    {ω : Path} {t : Time} (ht : ω ∈ canonicalStoppedSection σ A t) :
    ω ∈ canonicalStoppedEvent σ A := by
  obtain ⟨T, hT, hAlive⟩ := exists_later_alive ht.1
  obtain ⟨q, hq₁, hq₂⟩ := exists_rationalTime_between hT
  have hAliveq := alive_of_le hq₂.le hAlive
  have hAt : canonicalPrefixToTail (rationalTime q) ω ∈ {w | σ w ≤ t} ∩ A :=
    (tailPast_mem_iff_of_agree (hA t) (prefix_agrees hq₁.le hAliveq)).1 ht.2
  exact mem_iUnion.mpr ⟨q, hAliveq, hAt.1.trans hq₁.le, hAt.2⟩

private theorem canonicalStoppedEvent_inter_stopBy {σ : ConfigurationPath → Time}
    (hσ : IsBoundedStoppingTime σ) {A : Set ConfigurationPath}
    (hA : ∀ t, @MeasurableSet ConfigurationPath (pastSigma t) ({w | σ w ≤ t} ∩ A))
    (t : Time) :
    canonicalStoppedEvent σ A ∩ canonicalStopBy σ t =
      canonicalStoppedSection σ A t ∪
        ⋃ q : {q : ℚ // rationalTime q ≤ t}, canonicalStoppedSection σ A (rationalTime q.val) := by
  ext ω
  constructor
  · rintro ⟨hEvent, hStop⟩
    obtain ⟨q, hq⟩ := mem_iUnion.mp hEvent
    by_cases hqt : rationalTime q ≤ t
    · exact Or.inr (mem_iUnion.mpr ⟨⟨q, hqt⟩, hq⟩)
    · have htq := (le_of_not_ge hqt)
      have hAlive : ω.val t ≠ cemetery := alive_of_le htq hq.1
      have hShort : σ (canonicalPrefixToTail t ω) ≤ t :=
        hStop.resolve_left (not_not_intro hAlive)
      have hLong : σ (canonicalPrefixToTail (rationalTime q) ω) ≤ t :=
        (tailPast_mem_iff_of_agree (hσ.2 t) (prefix_agrees htq hq.1)).1 hShort
      refine Or.inl ⟨hAlive, ?_⟩
      exact (tailPast_mem_iff_of_agree (hA t) (prefix_agrees htq hq.1)).2 ⟨hLong, hq.2.2⟩
  · rintro (ht | hq)
    · exact ⟨mem_canonicalStoppedEvent_of_section hA ht, Or.inr ht.2.1⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hq
      refine ⟨mem_iUnion.mpr ⟨q.val, hq⟩, (canonicalStop_le_iff hσ ω t).1 ?_⟩
      exact ((canonicalStop_le_iff hσ ω (rationalTime q.val)).2 (Or.inr hq.2.1)).trans q.property

/-- Extend a bounded stopping time and each event at that time to the killed
canonical path space. The extension uses stopped prefixes and stops by
the first cemetery visit. On globally living paths it agrees exactly. -/
theorem exists_canonicalStoppingTime_extension {σ : ConfigurationPath → Time}
    (hσ : IsBoundedStoppingTime σ) :
    ∃ τ : Path → Time, IsPathStoppingTime (fun ω => (τ ω : WithTop Time)) ∧
      (∀ ω, (∀ t : Time, ω.val t ≠ cemetery) → τ ω = σ (canonicalPathToTail ω)) ∧
      ∀ A : Set ConfigurationPath,
        (∀ t, @MeasurableSet ConfigurationPath (pastSigma t) ({w | σ w ≤ t} ∩ A)) →
        ∃ B : Set Path, IsBeforeStoppingTime (fun ω => (τ ω : WithTop Time)) B ∧
          ∀ ω, (∀ t : Time, ω.val t ≠ cemetery) → (ω ∈ B ↔ canonicalPathToTail ω ∈ A) := by
  let τ := canonicalStop σ
  have hSublevel (t : Time) : {ω | (τ ω : WithTop Time) ≤ (t : WithTop Time)} =
      canonicalStopBy σ t := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, τ, canonicalStop_le_iff hσ]
  refine ⟨τ, fun t => hSublevel t ▸ measurableSet_canonicalStopBy hσ t, ?_, ?_⟩
  · intro ω hAlive
    have hEq (t : Time) : τ ω ≤ t ↔ σ (canonicalPathToTail ω) ≤ t :=
      (canonicalStop_le_iff hσ ω t).trans
        ((or_iff_right (not_not_intro (hAlive t))).trans
          (tailPast_mem_iff_of_agree (hσ.2 t) (prefix_agrees_full ω hAlive t)))
    exact le_antisymm ((hEq _).2 le_rfl) ((hEq _).1 le_rfl)
  · intro A hA
    refine ⟨canonicalStoppedEvent σ A, ?_, ?_⟩
    · intro t
      rw [hSublevel t, canonicalStoppedEvent_inter_stopBy hσ hA]
      let : MeasurableSpace Path := pathFiltration t
      exact (measurableSet_canonicalStoppedSection hA t).union
        (.iUnion fun q => pathFiltration_mono q.property _ (measurableSet_canonicalStoppedSection hA _))
    · intro ω hAlive
      constructor
      · intro h
        obtain ⟨q, hq⟩ := mem_iUnion.mp h
        exact ((tailPast_mem_iff_of_agree (hA (rationalTime q))
          (prefix_agrees_full ω hAlive _)).1 hq.2).2
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_ge (σ (canonicalPathToTail ω))
        have ht : σ (canonicalPathToTail ω) ≤ rationalTime (n : ℚ) := by
          simpa [rationalTime] using hn
        have hAt : canonicalPrefixToTail (rationalTime (n : ℚ)) ω ∈
            {w | σ w ≤ rationalTime (n : ℚ)} ∩ A :=
          (tailPast_mem_iff_of_agree (hA _) (prefix_agrees_full ω hAlive _)).2 ⟨ht, h⟩
        exact mem_iUnion.mpr ⟨n, hAlive _, hAt⟩

end

end CollisionNoncollision

end
