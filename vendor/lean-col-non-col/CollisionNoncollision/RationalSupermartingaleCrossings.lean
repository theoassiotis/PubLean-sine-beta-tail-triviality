module

public import CollisionNoncollision.RationalSupermartingaleUpcrossing

/-! Ordered finite crossing witnesses for rational-time regularization. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem crossingList_le_upcrossingsBefore {Ω : Type*} (f : ℕ → Ω → ℝ)
    {a b : ℝ} (hab : a < b) (ω : Ω) (l : List (ℕ × ℕ))
    (horder : l.Pairwise (fun p q => p.2 < q.1))
    (hpair : ∀ p ∈ l, p.1 ≤ p.2)
    (hval : ∀ p ∈ l, f p.1 ω < a ∧ b < f p.2 ω)
    (start finish : ℕ) (hsf : start ≤ finish)
    (hstart : ∀ p ∈ l, start ≤ p.1) (hfinish : ∀ p ∈ l, p.2 < finish) :
    upcrossingsBefore a b f start ω + l.length ≤ upcrossingsBefore a b f finish ω := by
  induction l generalizing start with
  | nil => simpa only [List.length_nil, Nat.add_zero] using upcrossingsBefore_mono hab hsf ω
  | cons p l ih =>
    have hp := hpair p (List.mem_cons_self ..)
    have hv := hval p (List.mem_cons_self ..)
    have hstep := upcrossingsBefore_lt_of_exists_upcrossing hab
      (hstart p (List.mem_cons_self ..)) hv.1 hp hv.2
    have htail := ih horder.tail
      (fun q hq => hpair q (List.mem_cons_of_mem _ hq))
      (fun q hq => hval q (List.mem_cons_of_mem _ hq))
      (p.2 + 1) (Nat.succ_le_of_lt (hfinish p (List.mem_cons_self ..)))
      (fun q hq => Nat.succ_le_of_lt ((List.pairwise_cons.mp horder).1 q hq))
      (fun q hq => hfinish q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons]
    omega

def HasOrderedCrossings {ι Ω : Type*} [Preorder ι] (f : ι → Ω → ℝ)
    (a b : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∃ l : List (ι × ι), l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧
    ∀ p ∈ l, p.1 ≤ p.2 ∧ f p.1 ω < a ∧ b < f p.2 ω

private def orderedCrossingEvent {ι Ω : Type*} [Preorder ι] (f : ι → Ω → ℝ)
    (a b : ℝ) (k : ℕ) (l : List (ι × ι)) : Set Ω :=
  {ω | l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧
    ∀ p ∈ l, p.1 ≤ p.2 ∧ f p.1 ω < a ∧ b < f p.2 ω}

private theorem measurableSet_orderedCrossingEvent {ι Ω : Type*} [Preorder ι]
    [MeasurableSpace Ω] (f : ι → Ω → ℝ) (hf : ∀ t, Measurable (f t))
    (a b : ℝ) (k : ℕ) (l : List (ι × ι)) : MeasurableSet (orderedCrossingEvent f a b k l) := by
  classical
  have he : orderedCrossingEvent f a b k l =
      (if l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧ (∀ p ∈ l, p.1 ≤ p.2)
      then ⋂ p ∈ l.toFinset, {ω | f p.1 ω < a} ∩ {ω | b < f p.2 ω} else ∅) := by
    ext ω
    simp only [orderedCrossingEvent, mem_ofPred_eq]
    split_ifs with h
    · simpa only [mem_iInter, mem_inter_iff, List.mem_toFinset, mem_ofPred_eq] using
        (show (l.length = k ∧ l.Pairwise (fun p q => p.2 < q.1) ∧
          ∀ p ∈ l, p.1 ≤ p.2 ∧ f p.1 ω < a ∧ b < f p.2 ω) ↔
          ∀ p ∈ l, f p.1 ω < a ∧ b < f p.2 ω from by
            constructor
            · intro hh p hp; exact (hh.2.2 p hp).2
            · intro hh; exact ⟨h.1, h.2.1, fun p hp => ⟨h.2.2 p hp, hh p hp⟩⟩)
    · simp only [mem_empty_iff_false, iff_false, not_and]
      intro hlen hord hval
      exact h ⟨hlen, hord, fun p hp => (hval p hp).1⟩
  rw [he]
  split_ifs
  · exact l.toFinset.measurableSet_biInter fun p _ =>
      (measurableSet_lt (hf p.1) measurable_const).inter (measurableSet_lt measurable_const (hf p.2))
  · exact MeasurableSet.empty

private def sortedObservation {ι : Type*} [LinearOrder ι] (s : Finset ι) (hs : s.Nonempty)
    (n : ℕ) : ι := s.orderEmbOfFin rfl
      ⟨min n (s.card - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Finset.card_pos.mpr hs) zero_lt_one)⟩

private theorem monotone_sortedObservation {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (hs : s.Nonempty) : Monotone (sortedObservation s hs) :=
  fun _ _ h => (s.orderEmbOfFin rfl).monotone (show min _ _ ≤ min _ _ from min_le_min_right _ h)

private def observationRank {ι : Type*} [LinearOrder ι] (s : Finset ι) (t : ι) : ℕ :=
  if ht : t ∈ s then ((s.orderIsoOfFin rfl).symm ⟨t, ht⟩).val else 0

private theorem observationRank_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {t : ι} (ht : t ∈ s) : observationRank s t < s.card := by
  simp only [observationRank, dite_eq_left ht]
  exact Fin.isLt _

private theorem observationRank_le {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {t v : ι} (ht : t ∈ s) (hv : v ∈ s) (htv : t ≤ v) : observationRank s t ≤ observationRank s v := by
  simp only [observationRank, dite_eq_left ht, dite_eq_left hv]
  exact (s.orderIsoOfFin rfl).symm.monotone htv

private theorem observationRank_strict {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {t v : ι} (ht : t ∈ s) (hv : v ∈ s) (htv : t < v) : observationRank s t < observationRank s v := by
  simp only [observationRank, dite_eq_left ht, dite_eq_left hv]
  exact (s.orderIsoOfFin rfl).symm.strictMono htv

private theorem sortedObservation_rank {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (hs : s.Nonempty) {t : ι} (ht : t ∈ s) : sortedObservation s hs (observationRank s t) = t := by
  let i := (s.orderIsoOfFin rfl).symm ⟨t, ht⟩
  have hi : i.val ≤ s.card - 1 := Nat.le_sub_one_of_lt i.2
  have hr : observationRank s t = i.val := by simp only [observationRank, dite_eq_left ht, i]
  unfold sortedObservation
  rw [hr]
  have he : (⟨min i.val (s.card - 1), lt_of_le_of_lt (min_le_left _ _) i.2⟩ : Fin s.card) = i :=
    Fin.ext (min_eq_left hi)
  rw [he]
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)

private theorem crossingEvent_rank_bound {ι Ω : Type*} [LinearOrder ι]
    (f : ι → Ω → ℝ) {a b : ℝ} (hab : a < b) {k : ℕ} {l : List (ι × ι)}
    (s : Finset ι) (hs : s.Nonempty) (hmem : ∀ p ∈ l, p.1 ∈ s ∧ p.2 ∈ s)
    {ω : Ω} (hω : ω ∈ orderedCrossingEvent f a b k l) :
    k ≤ upcrossingsBefore a b (fun n => f (sortedObservation s hs n)) s.card ω := by
  let L := l.map (fun p => (observationRank s p.1, observationRank s p.2))
  have horder : L.Pairwise (fun p q => p.2 < q.1) := by
    rw [List.pairwise_map]
    exact hω.2.1.imp_of_mem fun {p q} hp hq hpq =>
      observationRank_strict s (hmem p hp).2 (hmem q hq).1 hpq
  have hpair : ∀ p ∈ L, p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact observationRank_le s (hmem q hq).1 (hmem q hq).2 (hω.2.2 q hq).1
  have hval : ∀ p ∈ L, f (sortedObservation s hs p.1) ω < a ∧ b < f (sortedObservation s hs p.2) ω := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa only [sortedObservation_rank s hs (hmem q hq).1, sortedObservation_rank s hs (hmem q hq).2]
      using (hω.2.2 q hq).2
  have hfinish : ∀ p ∈ L, p.2 < s.card := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact observationRank_lt s (hmem q hq).2
  have hh := crossingList_le_upcrossingsBefore (fun n => f (sortedObservation s hs n)) hab ω L
    horder hpair hval 0 s.card (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hfinish
  simpa only [upcrossingsBefore_zero, Nat.zero_add, L, List.length_map, hω.1] using hh

private theorem finite_crossing_probability_bound {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C)
    {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 0 < k) (F : Finset (List (ι × ι))) :
    ENNReal.ofReal ((b - a) * k) * ν (⋃ l ∈ F, orderedCrossingEvent (fun t ω => -Y t ω) a b k l) ≤
      ENNReal.ofReal ((C + |a|) * (ν univ).toReal) := by
  classical
  let s : Finset ι := F.biUnion (fun l => l.toFinset.biUnion (fun p => {p.1, p.2}))
  let E := ⋃ l ∈ F, orderedCrossingEvent (fun t ω => -Y t ω) a b k l
  have hmem (l : List (ι × ι)) (hl : l ∈ F) (p : ι × ι) (hp : p ∈ l) : p.1 ∈ s ∧ p.2 ∈ s := by
    constructor <;> apply Finset.mem_biUnion.mpr ⟨l, hl, ?_⟩ <;>
      exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩
  have hE : MeasurableSet E := F.measurableSet_biUnion fun l _ =>
    measurableSet_orderedCrossingEvent _ (fun t =>
      ((hY.stronglyMeasurable t).measurable.mono (ℱ.le t) le_rfl).neg) a b k l
  by_cases hs : s.Nonempty
  · let r := sortedObservation s hs
    let U (ω : Ω) : ℝ := upcrossingsBefore a b (fun n ω => -Y (r n) ω) s.card ω
    have hU : Integrable U ν :=
      ((supermartingale_timeChange hY r (monotone_sortedObservation s hs)).neg).stronglyAdapted.integrable_upcrossingsBefore hab
    have hThreshold (ω : Ω) (hω : ω ∈ E) : (k : ℝ) ≤ U ω := by
      obtain ⟨l, hl, hωl⟩ := mem_iUnion₂.mp hω
      change (k : ℝ) ≤ (upcrossingsBefore a b (fun n ω => -Y (sortedObservation s hs n) ω) s.card ω : ℝ)
      exact_mod_cast crossingEvent_rank_bound (fun t ω => -Y t ω) hab s hs (hmem l hl) hωl
    have hLower := setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) hThreshold hU.integrableOn
    have hWhole : (k : ℝ) * (ν E).toReal ≤ ∫ ω, U ω ∂ν :=
      hLower.trans (setIntegral_le_integral hU (Eventually.of_forall fun _ => Nat.cast_nonneg _))
    have hEstimate := supermartingale_sample_upcrossing_bound hY hBound r (monotone_sortedObservation s hs) a b s.card
    have hh : ((b - a) * k) * (ν E).toReal ≤ (C + |a|) * (ν univ).toReal := by
      calc
        _ = (b - a) * ((k : ℝ) * (ν E).toReal) := by ring
        _ ≤ (b - a) * (∫ ω, U ω ∂ν) := mul_le_mul_of_nonneg_left hWhole (sub_pos.mpr hab).le
        _ ≤ _ := hEstimate
    have he := ENNReal.ofReal_le_ofReal hh
    simpa only [Measure.real, ENNReal.ofReal_mul (mul_nonneg (sub_pos.mpr hab).le (Nat.cast_nonneg k)),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using he
  · have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨l, hl, hωl⟩ := mem_iUnion₂.mp hω
      have hln : l ≠ [] := by
        intro hh
        have hh' := hωl.1
        rw [hh, List.length_nil] at hh'
        omega
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hln
      exact hs ⟨p.1, (hmem l hl p hp).1⟩
    change ENNReal.ofReal ((b - a) * k) * ν E ≤ _
    rw [he, measure_empty, mul_zero]
    exact bot_le

/-- A uniform bound over all ordered finite crossing witnesses on a countable
time order. Every finite family is embedded in one common ordered refinement. -/
theorem supermartingale_orderedCrossings_probability_bound {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C)
    {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal ((b - a) * k) * ν {ω | HasOrderedCrossings (fun t ω => -Y t ω) a b k ω} ≤
      ENNReal.ofReal ((C + |a|) * (ν univ).toReal) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (List (ι × ι))
  let E (l : List (ι × ι)) := orderedCrossingEvent (fun t ω => -Y t ω) a b k l
  have hEvent : {ω | HasOrderedCrossings (fun t ω => -Y t ω) a b k ω} = ⋃ n : ℕ, E (e n) := by
    ext ω
    simp only [HasOrderedCrossings, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨l, hl⟩ => by obtain ⟨n, rfl⟩ := he l; exact ⟨n, hl⟩,
      fun ⟨n, hn⟩ => ⟨e n, hn⟩⟩
  rw [hEvent, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  apply iSup_le
  intro n
  have hFinite : accumulate (fun j : ℕ => E (e j)) n =
      ⋃ l ∈ (Finset.range (n + 1)).image e, E l := by
    ext ω
    constructor
    · intro hω
      obtain ⟨j, hj, hωj⟩ := mem_accumulate.mp hω
      exact mem_iUnion₂.mpr ⟨e j, Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, hωj⟩
    · intro hω
      obtain ⟨l, hl, hωl⟩ := mem_iUnion₂.mp hω
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
      exact mem_accumulate.mpr ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hωl⟩
  rw [hFinite]
  exact finite_crossing_probability_bound hY hBound hab hk _

theorem supermartingale_ae_finite_orderedCrossings {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂ν, ∃ k : ℕ, ¬ HasOrderedCrossings (fun t ω => -Y t ω) a b k ω := by
  let B := {ω | ∀ k : ℕ, HasOrderedCrossings (fun t ω => -Y t ω) a b k ω}
  let D := (ENNReal.ofReal ((C + |a|) * (ν univ).toReal)).toReal
  have hBoundReal (n : ℕ) : ((b - a) * ((n : ℝ) + 1)) * (ν B).toReal ≤ D := by
    have hSub : B ⊆ {ω | HasOrderedCrossings (fun t ω => -Y t ω) a b (n + 1) ω} :=
      fun ω hω => hω (n + 1)
    have hh := (mul_le_mul' (le_rfl : ENNReal.ofReal ((b - a) * (n + 1 : ℕ)) ≤ _)
      (measure_mono hSub)).trans (supermartingale_orderedCrossings_probability_bound hY hBound hab (Nat.zero_lt_succ n))
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simp only [ENNReal.toReal_mul, Nat.cast_add, Nat.cast_one] at hh'
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hab).le (by positivity))] at hh'
    exact hh'
  have hp : (ν B).toReal = 0 := by
    by_contra hp0
    have hp : 0 < (ν B).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hgap : 0 < (b - a) * (ν B).toReal := mul_pos (sub_pos.mpr hab) hp
    obtain ⟨n, hn⟩ := exists_nat_gt (D / ((b - a) * (ν B).toReal))
    have hgt : D < (n : ℝ) * ((b - a) * (ν B).toReal) := (div_lt_iff₀ hgap).mp hn
    have hh := hBoundReal n
    nlinarith
  have hB : ν B = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hp).resolve_right (measure_ne_top _ _)
  apply ae_iff.mpr
  simpa only [not_exists, not_not] using hB

/-- One sample-null exceptional set suffices for finite ordered crossings
between every pair of rational levels. This is a time-order statement,
not a separate exceptional set for each chosen observation sequence. -/
theorem supermartingale_ae_all_rational_finite_orderedCrossings {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C) :
    ∀ᵐ ω ∂ν, ∀ a b : ℚ, a < b → ∃ k : ℕ,
      ¬ HasOrderedCrossings (fun t ω => -Y t ω) (a : ℝ) (b : ℝ) k ω := by
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro a b hab
  exact supermartingale_ae_finite_orderedCrossings hY hBound (by exact_mod_cast hab)

end
end CollisionNoncollision
end
