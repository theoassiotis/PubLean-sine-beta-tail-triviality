module

public import SineBetaDLR.CircularLift
public import SineBetaDLR.MarkedConfigurationBorel
public import SineBetaDLR.VagueRootContinuity
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal NNReal

namespace SineBetaDLR
noncomputable section

local instance instVagueTopologyLocalConvergence : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem vague_eq_induced_coordinates :
    Configuration.vagueTopology = TopologicalSpace.induced Configuration.vagueCoordinates inferInstance := by
  apply le_antisymm
  · exact (continuous_pi fun f : Configuration.VagueTest =>
      Configuration.continuous_integral_test f.val f.property.1 f.property.2).le_induced
  · apply le_iInf
    intro f
    let : TopologicalSpace Configuration :=
      TopologicalSpace.induced Configuration.vagueCoordinates inferInstance
    have hc : Continuous Configuration.vagueCoordinates := continuous_induced_dom
    exact ((continuous_apply f).comp hc).le_induced

private def vagueCylinder : Set (Set Configuration) :=
  {S | ∃ (I : Finset Configuration.VagueTest) (A : Configuration.VagueTest → Set ℝ),
    (∀ f ∈ I, IsOpen (A f)) ∧ S = Configuration.vagueCoordinates ⁻¹' (Set.pi (I : Set _) A)}

private theorem isOpen_vagueCylinder {S : Set Configuration} (h : S ∈ vagueCylinder) : IsOpen S := by
  obtain ⟨I, A, hA, rfl⟩ := h
  have hcoords : Continuous Configuration.vagueCoordinates := continuous_pi fun f =>
    Configuration.continuous_integral_test f.val f.property.1 f.property.2
  exact (isOpen_set_pi I.finite_toSet hA).preimage hcoords

private theorem vagueCylinder_exists_nhds_subset (U : Set Configuration) (hU : IsOpen U)
    (γ : Configuration) (hγ : γ ∈ U) :
    ∃ S ∈ vagueCylinder, S ∈ 𝓝 γ ∧ S ⊆ U := by
  have ho : @IsOpen Configuration
      (TopologicalSpace.induced Configuration.vagueCoordinates inferInstance) U := by
    rw [← vague_eq_induced_coordinates]
    exact hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ho
  have hN := hO.mem_nhds hγ
  simp only [nhds_pi, Filter.mem_pi'] at hN
  obtain ⟨I, A, hA, hSub⟩ := hN
  let T := Configuration.vagueCoordinates ⁻¹' (Set.pi (I : Set _) (fun f => interior (A f)))
  have hT : T ∈ vagueCylinder := ⟨I, _, fun _ _ => isOpen_interior, rfl⟩
  have hγT : γ ∈ T := fun f _ => mem_interior_iff_mem_nhds.mpr (hA f)
  refine ⟨T, hT, (isOpen_vagueCylinder hT).mem_nhds hγT, ?_⟩
  exact fun η hη => hSub (fun f hf => interior_subset (hη f hf))

private theorem eventual_vagueCoordinates_restrict_cell (f : Configuration.VagueTest) :
    ∀ᶠ n : ℕ in atTop, ∀ γ : Configuration,
      Configuration.vagueCoordinates (γ.restrict (circularCell (n+1)) measurableSet_Ico) f =
        Configuration.vagueCoordinates γ f := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp f.property.2.isBounded
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |r| + 2)
  filter_upwards [eventually_ge_atTop m] with n hn γ
  have hn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
  change (∫ x in circularCell (n+1), f.val x ∂γ.measure) = ∫ x, f.val x ∂γ.measure
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra h
  have hnorm := hr x (subset_tsupport f.val h)
  change |x| ≤ r at hnorm
  apply hx
  change -(↑(n+1) : ℝ) / 2 ≤ x ∧ x < (↑(n+1) : ℝ) / 2
  push_cast
  have rpos := le_abs_self r
  constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2]

private theorem eventual_vagueCylinder_restrict_cell {S : Set Configuration} (h : S ∈ vagueCylinder) :
    ∀ᶠ n : ℕ in atTop, ∀ γ : Configuration,
      γ.restrict (circularCell (n+1)) measurableSet_Ico ∈ S ↔ γ ∈ S := by
  obtain ⟨I, A, hA, rfl⟩ := h
  have he := (eventually_all_finset I).mpr
    (fun f _ => eventual_vagueCoordinates_restrict_cell f)
  filter_upwards [he] with n hn γ
  change (∀ f ∈ I, Configuration.vagueCoordinates
      (γ.restrict (circularCell (n+1)) measurableSet_Ico) f ∈ A f) ↔
    ∀ f ∈ I, Configuration.vagueCoordinates γ f ∈ A f
  constructor
  · intro hp f hf
    rw [← hn f hf γ]
    exact hp f hf
  · intro hp f hf
    rw [hn f hf γ]
    exact hp f hf

private theorem eventual_vagueCylinder_union_measure_eq (β : ℝ)
    (T : Finset (Set Configuration)) (hT : ∀ S ∈ T, S ∈ vagueCylinder) :
    ∀ᶠ n : ℕ in atTop,
      periodicCircularLaw β (n+1) (Nat.succ_pos n) (⋃ S ∈ T, S) =
        circularConfigurationLaw β (n+1) (⋃ S ∈ T, S) := by
  let U := ⋃ S ∈ T, S
  have hU : IsOpen U := isOpen_biUnion fun S hS => isOpen_vagueCylinder (hT S hS)
  have he := (eventually_all_finset T).mpr (fun S hS => eventual_vagueCylinder_restrict_cell (hT S hS))
  filter_upwards [he] with n hn
  have hR : Measurable (fun γ : Configuration => γ.restrict (circularCell (n+1)) measurableSet_Ico) :=
    Configuration.measurable_restrict measurableSet_Ico
  change periodicCircularLaw β (n+1) (Nat.succ_pos n) U = circularConfigurationLaw β (n+1) U
  rw [← periodicCircularLaw_restrict_cell β (n+1) (Nat.succ_pos n),
    Measure.map_apply hR hU.measurableSet]
  congr 1
  ext γ
  simp only [U, mem_iUnion, exists_prop, mem_preimage]
  constructor
  · rintro ⟨S, hS, hγ⟩
    exact ⟨S, hS, (hn S hS γ).mpr hγ⟩
  · rintro ⟨S, hS, hγ⟩
    exact ⟨S, hS, (hn S hS γ).mp hγ⟩

/-- Weak convergence of the centered circular configurations implies weak
convergence of their stationary periodic extensions. The two laws agree
eventually on finite unions of vague cylinders. -/
theorem IsSineBeta.tendsto_periodicCircularProcess {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hP : IsSineBeta β P) :
    Tendsto (fun n : ℕ => periodicCircularProcess β hβ (n+1) (Nat.succ_pos n)) atTop (𝓝 P) := by
  let C : ℕ → PointProcess := fun n =>
    ⟨circularConfigurationLaw β (n+1), circularConfigurationLaw_probability hβ (n+1)⟩
  let Q := fun n : ℕ => periodicCircularProcess β hβ (n+1) (Nat.succ_pos n)
  have hC : Tendsto C atTop (𝓝 P) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    exact (hP f f.continuous f.continuous.measurable f.isBounded_range).comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).mpr (fun r hr => ?_)
  obtain ⟨T, hT, htr, htg⟩ :=
    P.exists_lt_measure_biUnion_of_isOpen vagueCylinder_exists_nhds_subset hG hr
  let U := ⋃ S ∈ T, S
  have hU : IsOpen U := isOpen_biUnion fun S hS => isOpen_vagueCylinder (hT S hS)
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hC hU
  have hr' : (r : ℝ≥0∞) < (P : Measure Configuration) U := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top (P : Measure Configuration) U)]
    exact ENNReal.coe_lt_coe.mpr htr
  have ht := eventually_lt_of_lt_liminf (hr'.trans_le hl)
  filter_upwards [ht, eventual_vagueCylinder_union_measure_eq β T hT] with n hn he
  have hlt : (r : ℝ≥0∞) < (Q n : Measure Configuration) U := by
    exact hn.trans_eq he.symm
  have hlt' : r < Q n U := by
    apply ENNReal.coe_lt_coe.mp
    change (r : ℝ≥0∞) < (((Q n : Measure Configuration) U).toNNReal : ℝ≥0∞)
    rwa [ENNReal.coe_toNNReal (measure_ne_top (Q n : Measure Configuration) U)]
  exact hlt'.trans_le (ProbabilityMeasure.apply_mono _ htg)

/-- Stationarity of the Sine-beta weak limit follows from the periodic lifts
and joint vague continuity of translation. -/
theorem IsSineBeta.isStationary {β : ℝ} {P : PointProcess} (hβ : 0 < β)
    (hP : IsSineBeta β P) : IsStationary P := by
  intro t
  let Q := fun n : ℕ => periodicCircularProcess β hβ (n+1) (Nat.succ_pos n)
  let A := fun γ : Configuration => γ.translate t
  have hA : Continuous A :=
    Configuration.continuous_translate_joint.comp (continuous_id.prodMk continuous_const)
  have hQ := hP.tendsto_periodicCircularProcess hβ
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hQ hA
  have he (n : ℕ) : (Q n).map A = Q n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact periodicCircularProcess_stationary β hβ (n+1) (Nat.succ_pos n) t
  have hmap' : Tendsto Q atTop (𝓝 (P.map A)) := hmap.congr he
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap' hQ)

private def robustVagueCylinders (G : Set Configuration) : Set (Set Configuration) :=
  {U | IsOpen U ∧ ∃ (D : Finset Configuration.VagueTest) (δ : Configuration.VagueTest → ℝ),
    (∀ f ∈ D, 0 < δ f) ∧ ∀ x ∈ U, ∀ y : Configuration,
      (∀ f ∈ D, |Configuration.vagueCoordinates y f - Configuration.vagueCoordinates x f| ≤ δ f) →
        y ∈ G}

private theorem robustVagueCylinder_exists_nhds_subset (G : Set Configuration) (hG : IsOpen G)
    (γ : Configuration) (hγ : γ ∈ G) :
    ∃ U ∈ robustVagueCylinders G, U ∈ 𝓝 γ ∧ U ⊆ G := by
  obtain ⟨U, ⟨D, A, hA, rfl⟩, hUN, hUG⟩ := vagueCylinder_exists_nhds_subset G hG γ hγ
  have hγU := mem_of_mem_nhds hUN
  have hBall (f : Configuration.VagueTest) : ∃ δ : ℝ, 0 < δ ∧
      (f ∈ D → Metric.ball (Configuration.vagueCoordinates γ f) (δ + δ) ⊆ A f) := by
    by_cases hf : f ∈ D
    · obtain ⟨ε, hε, hSub⟩ := Metric.isOpen_iff.mp (hA f hf) _ (hγU f hf)
      exact ⟨ε / 2, half_pos hε, fun _ => by simpa only [add_halves] using hSub⟩
    · exact ⟨1, one_pos, fun h => (hf h).elim⟩
  choose δ hδ hSub using hBall
  let V := Configuration.vagueCoordinates ⁻¹'
    (Set.pi (D : Set _) (fun f => Metric.ball (Configuration.vagueCoordinates γ f) (δ f)))
  have hV : IsOpen V := isOpen_vagueCylinder ⟨D, _, fun _ _ => Metric.isOpen_ball, rfl⟩
  have hγV : γ ∈ V := fun f _ => Metric.mem_ball_self (hδ f)
  have hStable (x : Configuration) (hx : x ∈ V) (y : Configuration)
      (hClose : ∀ f ∈ D, |Configuration.vagueCoordinates y f - Configuration.vagueCoordinates x f| ≤ δ f) :
      y ∈ G := by
    apply hUG
    intro f hf
    apply hSub f hf
    have hxc : dist (Configuration.vagueCoordinates x f) (Configuration.vagueCoordinates γ f) < δ f :=
      hx f hf
    have hyx : dist (Configuration.vagueCoordinates y f) (Configuration.vagueCoordinates x f) ≤ δ f := by
      simpa only [Real.dist_eq] using hClose f hf
    exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt hyx hxc)
  exact ⟨V, ⟨hV, D, δ, fun f _ => hδ f, hStable⟩, hV.mem_nhds hγV,
    fun x hx => hStable x hx x (fun f _ => by simpa only [sub_self, abs_zero] using (hδ f).le)⟩

private theorem tendsto_measure_finset_biUnion_zero {ι Ω J : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (ν : ι → Measure Ω) (D : Finset J) (A : J → Set Ω)
    (hA : ∀ j ∈ D, Tendsto (fun i => ν i (A j)) l (𝓝 0)) :
    Tendsto (fun i => ν i (⋃ j ∈ D, A j)) l (𝓝 0) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))
  | insert j D hj ih =>
    have hcont := (hA j (Finset.mem_insert_self j D)).add
      (ih fun z hz => hA z (Finset.mem_insert_of_mem hz))
    rw [zero_add] at hcont
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcont
      (Eventually.of_forall fun _ => zero_le)
    exact Eventually.of_forall fun i => by
      rw [Finset.set_biUnion_insert]
      exact measure_union_le _ _

private theorem exists_finite_robustVagueCover (Q : PointProcess) {G : Set Configuration}
    (hG : IsOpen G) {r : ℝ≥0} (hr : r < Q G) :
    ∃ T : Finset (Set Configuration), (∀ S ∈ T, S ∈ robustVagueCylinders G) ∧
      r < Q (⋃ S ∈ T, S) := by
  have h (x : G) := robustVagueCylinder_exists_nhds_subset G hG x x.property
  choose U hu hn hs using h
  have hOpen (x : G) : IsOpen (U x) := (hu x).1
  have hCover : (⋃ x : G, U x) = G := by
    apply Set.Subset.antisymm (iUnion_subset hs)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_of_mem_nhds (hn ⟨x,hx⟩)⟩
  obtain ⟨I,hI,hIU⟩ := TopologicalSpace.isOpen_iUnion_countable U hOpen
  have hIG : (⋃ x ∈ I, U x) = G := hIU.trans hCover
  have hNon : I.Nonempty := by
    by_contra hEmpty
    have he : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
    have hmeasure := congrArg (fun S : Set Configuration => Q S) hIG
    simp [he] at hmeasure
    rw [← hmeasure] at hr
    exact not_lt_zero hr
  obtain ⟨f,hf⟩ := hI.exists_eq_range hNon
  have hFG : (⋃ j : ℕ, U (f j)) = G := by simpa only [hf, biUnion_range] using hIG
  have hL : Tendsto (fun m : ℕ => Q (accumulate (U ∘ f) m)) atTop (𝓝 (Q G)) := by
    rw [← congrArg (fun S : Set Configuration => Q S) hFG]
    exact (ENNReal.tendsto_toNNReal_iff (by simp) (by simp)).2 tendsto_measure_iUnion_accumulate
  obtain ⟨m, hm⟩ := (hL.eventually (Ioi_mem_nhds hr)).exists
  refine ⟨(Finset.range (m+1)).image (U ∘ f), ?_, ?_⟩
  · intro S hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    exact hu (f j)
  · convert hm
    simp [accumulate_def]

/-- The vague topology version of a coupling comparison. Closeness in
probability of every compactly supported test transfers the weak limit of
the first marginal to the second marginal. -/
theorem tendsto_vague_snd_of_fst_of_test_closeness {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (π : ι → ProbabilityMeasure (Configuration × Configuration)) (Q : PointProcess)
    (hFst : Tendsto (fun i => (π i).map Prod.fst) l (𝓝 Q))
    (hClose : ∀ (f : Configuration.VagueTest) (ε : ℝ), 0 < ε →
      Tendsto (fun i => (π i : Measure (Configuration × Configuration))
        {p | ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|})
        l (𝓝 0)) :
    Tendsto (fun i => (π i).map Prod.snd) l (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).mpr (fun r hr => ?_)
  obtain ⟨T, hT, hrT⟩ := exists_finite_robustVagueCover Q hG hr
  let U := ⋃ S ∈ T, S
  have hU : IsOpen U := isOpen_biUnion fun S hS => (hT S hS).1
  have hEvery (S : {S // S ∈ T}) : ∃ (D : Finset Configuration.VagueTest)
      (δ : Configuration.VagueTest → ℝ), (∀ f ∈ D, 0 < δ f) ∧ ∀ x ∈ S.val, ∀ y : Configuration,
      (∀ f ∈ D, |Configuration.vagueCoordinates y f - Configuration.vagueCoordinates x f| ≤ δ f) → y ∈ G :=
    (hT S.val S.property).2
  choose D δ hδ hStable using hEvery
  let bad (S : {S // S ∈ T}) : Set (Configuration × Configuration) :=
    ⋃ f ∈ D S, {p | δ S f < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|}
  let B : Set (Configuration × Configuration) := ⋃ S ∈ T.attach, bad S
  have hB : Tendsto (fun i => (π i : Measure (Configuration × Configuration)) B) l (𝓝 0) := by
    apply tendsto_measure_finset_biUnion_zero
    intro S _
    apply tendsto_measure_finset_biUnion_zero
    intro f hf
    exact hClose f (δ S f) (hδ S f hf)
  have hSub : Prod.fst ⁻¹' U ⊆ Prod.snd ⁻¹' G ∪ B := by
    intro p hp
    by_cases hBad : p ∈ B
    · exact Or.inr hBad
    apply Or.inl
    obtain ⟨S,hS,hpS⟩ := mem_iUnion₂.mp hp
    let s : {S // S ∈ T} := ⟨S,hS⟩
    apply hStable s p.1 hpS p.2
    intro f hf
    apply le_of_not_gt
    intro hc
    exact hBad (mem_iUnion₂.mpr ⟨s, Finset.mem_attach _ _, mem_iUnion₂.mpr ⟨f,hf,hc⟩⟩)
  have hProb (i : ι) : ((π i).map Prod.fst : Measure Configuration) U ≤
      ((π i).map Prod.snd : Measure Configuration) G +
        (π i : Measure (Configuration × Configuration)) B := by
    rw [ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable hU.measurableSet,
      ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable hG.measurableSet]
    exact (measure_mono hSub).trans (measure_union_le _ _)
  obtain ⟨s, hrs, hs⟩ := exists_between hrT
  have hs' : (s : ℝ≥0∞) < (Q : Measure Configuration) U := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top (Q : Measure Configuration) U)]
    exact ENNReal.coe_lt_coe.mpr hs
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hFst hU
  have hδ' : (0 : ℝ≥0∞) < ((s - r : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast tsub_pos_of_lt hrs
  filter_upwards [eventually_lt_of_lt_liminf (hs'.trans_le hLim),
    hB.eventually (Iio_mem_nhds hδ')] with i hi hb
  by_contra! hNot
  have hGle : ((π i).map Prod.snd : Measure Configuration) G ≤ (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr hNot
  have he : (r : ℝ≥0∞) + ((s - r : ℝ≥0) : ℝ≥0∞) = s := by
    exact_mod_cast add_tsub_cancel_of_le hrs.le
  exact hi.not_ge ((hProb i).trans_lt (calc
    _ ≤ (r : ℝ≥0∞) + (π i : Measure (Configuration × Configuration)) B := add_le_add hGle le_rfl
    _ < (r : ℝ≥0∞) + ((s - r : ℝ≥0) : ℝ≥0∞) := ENNReal.add_lt_add_left (by simp) hb
    _ = _ := he)).le

end
end SineBetaDLR
end
