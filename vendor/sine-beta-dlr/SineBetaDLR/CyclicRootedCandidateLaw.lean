module

public import SineBetaDLR.FixedSectorAveraging
public import SineBetaDLR.CircularGapPalmLaw
public import SineBetaDLR.OrdinaryRootedLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The positive-count rooted candidate sector in (83), with the empty
configuration assigned to the zero-count sector. -/
def cyclicRootedCandidateSector (P : PointProcess) (β : ℝ) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : Measure Configuration :=
  if hn : 0 < n then
    let : NeZero n := ⟨hn.ne'⟩
    (rootedCyclicGapLaw n (averagedNeutralSectorLaw P β hL n)).map (periodicGapRoot n)
  else Measure.dirac Configuration.empty

theorem cyclicRootedCandidateSector_probability (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (n : ℕ) :
    IsProbabilityMeasure (cyclicRootedCandidateSector P β hL n) := by
  unfold cyclicRootedCandidateSector
  split
  · rename_i hn
    let : NeZero n := ⟨hn.ne'⟩
    let := averagedNeutralSectorLaw_probability P hβ hL n
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_periodicGapRoot n).aemeasurable).mpr inferInstance
  · infer_instance

/-- Neutralising an atom-free simple observed box gives the source's open
simple sector, with exactly the observed count. -/
theorem candidateNeutralConfiguration_mem_simplePeriodSector {L : ℝ}
    (hL : 0 < L) (γ : Configuration) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hEnd : γ.measure {L} = 0)
    (hN : 0 < γ.count (box L)) :
    candidateNeutralConfiguration L hL γ ∈ simplePeriodSector (γ.count (box L)) := by
  let n := γ.count (box L)
  let a := (n : ℝ) / L
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hN) hL
  let ζ := γ.restrict (box L) (measurableSet_box L)
  have hζ := γ.restrict_fibre (measurableSet_box L) (isBounded_box L)
  have hζs := Configuration.restrict_simple hs (measurableSet_box L)
  have haL : a * L = n := div_mul_cancel₀ _ hL.ne'
  have hfibre : ζ.dilate a ha ∈ Configuration.fibre (box (n : ℝ)) n := by
    simpa only [haL] using Configuration.dilate_fibre ha hL hζ
  have hsingle (b : ℝ) : (ζ.dilate a ha).measure {a * b} = ζ.measure {b} := by
    change ζ.measure.map (fun t : ℝ => a * t) {a * b} = _
    rw [Measure.map_apply (measurable_const_mul a) (measurableSet_singleton _)]
    congr 1
    ext t
    simp [ha.ne']
  have hz : (ζ.dilate a ha).measure {0} = 0 := by
    rw [← mul_zero a, hsingle]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
  have hend : (ζ.dilate a ha).measure {(n : ℝ)} = 0 := by
    rw [← haL, hsingle]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hEnd.le) bot_le
  obtain ⟨u, hu, hubox, hrepr, _⟩ := exists_tuple_periodicComparisonBridge n hN
    (ζ.dilate a ha) hfibre (Configuration.dilate_simple ha hζs) hz hend
  have hopen := ofTuple_mem_fibre u hubox
  change (if hn : 0 < γ.count (box L) then _ else _) ∈ _
  rw [dite_eq_left hN]
  change ζ.dilate a ha ∈ simplePeriodSector n
  rw [hrepr]
  exact ⟨hopen.1, hopen.2, ofTuple_simple_of_injective u hu⟩

/-- Every positive averaged sector has the actual simple open-cell support.
Unit intensity removes the two deterministic endpoint atoms. -/
theorem averagedNeutralSectorLaw_ae_simplePeriodSector {P : PointProcess}
    (hI : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {β L : ℝ} (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ ζ ∂averagedNeutralSectorLaw P β hL n, ζ ∈ simplePeriodSector n := by
  unfold averagedNeutralSectorLaw
  split
  · rw [periodicGibbsConfigurationLaw]
    apply (ae_map_iff (Configuration.measurable_ofTuple n).aemeasurable
      (measurableSet_simplePeriodSector n)).mpr
    filter_upwards [ae_periodicCoordinateGibbs_injective_Ioo β n hn] with u hu
    have hf := ofTuple_mem_fibre u hu.2
    exact ⟨hf.1, hf.2, ofTuple_simple_of_injective u hu.1⟩
  · apply (ae_map_iff (measurable_candidateNeutralConfiguration hL).aemeasurable
      (measurableSet_simplePeriodSector n)).mpr
    filter_upwards [ae_cond_mem (measurableSet_countWindowSector L n),
      (cond_absolutelyContinuous (μ := (P : Measure Configuration))
        (s := countWindowSector L n)).ae_le hs,
      (cond_absolutelyContinuous (μ := (P : Measure Configuration))
        (s := countWindowSector L n)).ae_le (ae_measure_singleton_eq_zero hI 0),
      (cond_absolutelyContinuous (μ := (P : Measure Configuration))
        (s := countWindowSector L n)).ae_le (ae_measure_singleton_eq_zero hI L)] with γ hc hsγ h0 hEnd
    change γ.count (box L) = n at hc
    change candidateNeutralConfiguration L hL γ ∈ simplePeriodSector n
    simpa only [hc] using candidateNeutralConfiguration_mem_simplePeriodSector hL γ hsγ h0 hEnd
      (by simpa only [hc] using hn)

/-- The actual cyclically rooted candidate law of equation (83). The count
weights are sampled under the original process, without size bias. -/
def cyclicRootedCandidateLaw (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L) :
    Measure Configuration :=
  Measure.sum fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
    cyclicRootedCandidateSector P β hL n

theorem cyclicRootedCandidateLaw_probability (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) : IsProbabilityMeasure (cyclicRootedCandidateLaw P β hL) := by
  constructor
  rw [cyclicRootedCandidateLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hp (n : ℕ) : cyclicRootedCandidateSector P β hL n univ = 1 :=
    (cyclicRootedCandidateSector_probability P hβ hL n).measure_univ
  simp_rw [hp, mul_one]
  exact tsum_countWindowSector P L

/-- Probability packaging of the source law (83). -/
def cyclicRootedCandidateProcess (P : PointProcess) {β : ℝ} (hβ : 0 < β)
    {L : ℝ} (hL : 0 < L) : PointProcess :=
  ⟨cyclicRootedCandidateLaw P β hL, cyclicRootedCandidateLaw_probability P hβ hL⟩

/-- Probability packaging of the actual ordinary rooted law. -/
def ordinaryRootedProcess (P : PointProcess) {L : ℝ} (hL : 0 < L) : PointProcess :=
  ⟨ordinaryRootedLaw P L hL, inferInstance⟩

/-- The two configurations in the paper's same-rank coupling (87). -/
def cyclicOrdinaryRankPair (n : ℕ) [NeZero n] (p : Configuration × Fin n) :
    Configuration × Configuration :=
  (periodicGapRoot n (rootedCyclicGaps p.1 p.2),
    Configuration.reducedRoot (p.1, sortedCoordinates n p.1 p.2))

theorem measurable_cyclicOrdinaryRankPair (n : ℕ) [NeZero n] :
    Measurable (cyclicOrdinaryRankPair n) := by
  apply Measurable.prodMk
  · exact (measurable_periodicGapRoot n).comp measurable_rootedCyclicGaps
  · apply Configuration.measurable_reducedRoot.comp
    apply measurable_fst.prodMk
    apply measurable_from_prod_countable_left
    intro J
    exact (measurable_pi_apply J).comp (measurable_sortedCoordinates n)

/-- Sample the neutral configuration at fixed count, then an independent
uniform sorted rank, and retain both the cyclic and ordinary root. -/
def cyclicOrdinarySectorCoupling (P : PointProcess) (β : ℝ) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : Measure (Configuration × Configuration) :=
  if hn : 0 < n then
    let : NeZero n := ⟨hn.ne'⟩
    ((averagedNeutralSectorLaw P β hL n).prod (uniformRootRankMeasure n)).map
      (cyclicOrdinaryRankPair n)
  else Measure.dirac (Configuration.empty, Configuration.empty)

theorem cyclicOrdinarySectorCoupling_probability (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (n : ℕ) :
    IsProbabilityMeasure (cyclicOrdinarySectorCoupling P β hL n) := by
  unfold cyclicOrdinarySectorCoupling
  split
  · rename_i hn
    let : NeZero n := ⟨hn.ne'⟩
    let := averagedNeutralSectorLaw_probability P hβ hL n
    let := uniformRootRankMeasure_probability hn
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_cyclicOrdinaryRankPair n).aemeasurable).mpr inferInstance
  · infer_instance

/-- At each count, the first marginal is exactly the gap-root pushforward. -/
theorem cyclicOrdinarySectorCoupling_fst (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (n : ℕ) :
    (cyclicOrdinarySectorCoupling P β hL n).map Prod.fst =
      cyclicRootedCandidateSector P β hL n := by
  unfold cyclicOrdinarySectorCoupling cyclicRootedCandidateSector
  split
  · rename_i hn
    let : NeZero n := ⟨hn.ne'⟩
    let μ := averagedNeutralSectorLaw P β hL n
    let := averagedNeutralSectorLaw_probability P hβ hL n
    let := uniformRootRankMeasure_probability hn
    rw [Measure.map_map measurable_fst (measurable_cyclicOrdinaryRankPair n)]
    change (μ.prod (uniformRootRankMeasure n)).map
      (periodicGapRoot n ∘ (fun p : Configuration × Fin n => rootedCyclicGaps p.1 p.2)) =
      (rootedCyclicGapLaw n μ).map (periodicGapRoot n)
    rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ ((measurable_periodicGapRoot n).comp measurable_rootedCyclicGaps),
      rootedCyclicGapLaw, rootedCyclicGapKernel,
      Measure.map_comp _ _ (measurable_periodicGapRoot n)]
    congr 1
    exact congrArg (fun κ : Kernel Configuration Configuration => ⇑κ)
      (Kernel.map_comp_right _ measurable_rootedCyclicGaps (measurable_periodicGapRoot n))
  · simp

/-- The ordinary root output as a probability kernel on the original sample. -/
def ordinaryRootOutputKernel {L : ℝ} (hL : 0 < L) : Kernel Configuration Configuration :=
  (Kernel.id ×ₖ ordinaryBoxRootKernel L).map (ordinaryRootedConfiguration L hL)

theorem ordinaryRootOutputKernel_apply {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    ordinaryRootOutputKernel hL γ = (ordinaryBoxRootKernel L γ).map
      (fun x => ordinaryRootedConfiguration L hL (γ,x)) := by
  ext A hA
  rw [ordinaryRootOutputKernel, Kernel.map_apply' _ (measurable_ordinaryRootedConfiguration hL) _ hA,
    Kernel.id_prod_apply' _ _ ((measurable_ordinaryRootedConfiguration hL) hA),
    Measure.map_apply (f := fun x => ordinaryRootedConfiguration L hL (γ,x))
      ((measurable_ordinaryRootedConfiguration hL).comp measurable_prodMk_left) hA]
  rfl

theorem ordinaryRootOutputKernel_comp (P : PointProcess) {L : ℝ} (hL : 0 < L) :
    ordinaryRootOutputKernel hL ∘ₘ (P : Measure Configuration) = ordinaryRootedLaw P L hL := by
  rw [ordinaryRootedLaw, ordinaryBoxRootJoint, Measure.compProd_eq_comp_prod,
    Measure.map_comp _ _ (measurable_ordinaryRootedConfiguration hL)]
  rfl

private theorem ordinaryRootOutputKernel_count_zero {L : ℝ} (hL : 0 < L)
    (γ : Configuration) (hγ : γ.count (box L) = 0) :
    ordinaryRootOutputKernel hL γ = Measure.dirac Configuration.empty := by
  rw [ordinaryRootOutputKernel_apply]
  change (if γ.count (box L) = 0 then Measure.dirac (0 : ℝ) else _).map _ = _
  rw [ite_eq_left hγ, Measure.map_dirac' (f := fun x => ordinaryRootedConfiguration L hL (γ,x))
      ((measurable_ordinaryRootedConfiguration hL).comp measurable_prodMk_left)]
  rw [ordinaryRootedConfiguration_of_count_zero hL hγ]

/-- On every non-null sector, the second marginal is the actual ordinary
root kernel applied to the original conditional sample. -/
theorem cyclicOrdinarySectorCoupling_snd (P : PointProcess) {β L : ℝ}
    (hL : 0 < L) (n : ℕ) (hp : (P : Measure Configuration) (countWindowSector L n) ≠ 0)
    (hsector : ∀ᵐ ζ ∂averagedNeutralSectorLaw P β hL n,
      0 < n → ζ ∈ simplePeriodSector n) :
    (cyclicOrdinarySectorCoupling P β hL n).map Prod.snd =
      ordinaryRootOutputKernel hL ∘ₘ ((P : Measure Configuration)[|countWindowSector L n]) := by
  let C := (P : Measure Configuration)[|countWindowSector L n]
  have hC : IsProbabilityMeasure C := cond_isProbabilityMeasure hp
  by_cases hn : 0 < n
  · let : NeZero n := ⟨hn.ne'⟩
    have hneutral : averagedNeutralSectorLaw P β hL n = C.map (candidateNeutralConfiguration L hL) := by
      rw [averagedNeutralSectorLaw, ite_eq_right hp]
    have hgood : ∀ᵐ γ ∂C,
        candidateNeutralConfiguration L hL γ ∈ simplePeriodSector n := by
      have h := hsector.mono fun ζ hζ => hζ hn
      rw [hneutral] at h
      exact (ae_map_iff (measurable_candidateNeutralConfiguration hL).aemeasurable
        (measurableSet_simplePeriodSector n)).mp h
    ext A hA
    rw [Measure.map_apply measurable_snd hA, cyclicOrdinarySectorCoupling, dite_eq_left hn,
      Measure.map_apply (measurable_cyclicOrdinaryRankPair n) (hA.preimage measurable_snd),
      Measure.prod_apply ((hA.preimage measurable_snd).preimage (measurable_cyclicOrdinaryRankPair n))]
    rw [hneutral, lintegral_map'
      ((measurable_measure_prodMk_left
        (((hA.preimage measurable_snd).preimage (measurable_cyclicOrdinaryRankPair n)))).aemeasurable)
        (measurable_candidateNeutralConfiguration hL).aemeasurable]
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    apply lintegral_congr_ae
    filter_upwards [hgood, ae_cond_mem (measurableSet_countWindowSector L n)
      (μ := (P : Measure Configuration))] with γ hγ hc
    change γ.count (box L) = n at hc
    have he := uniformSortedRootLaw_eq_counted (candidateNeutralConfiguration L hL γ)
      measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2
    have hmap := congrArg (fun ρ : Measure Configuration => ρ A) he
    rw [Measure.map_apply (measurable_of_countable _) hA] at hmap
    change (uniformRootRankMeasure n) ((fun J => Configuration.reducedRoot
      (candidateNeutralConfiguration L hL γ, sortedCoordinates n (candidateNeutralConfiguration L hL γ) J)) ⁻¹' A) = _
    rw [hmap, ← hc]
    exact (congrArg (fun ρ : Measure Configuration => ρ A)
      ((ordinaryBoxRootKernel_map_eq_neutral_countedRoot hL γ (by simpa only [hc] using hn)).symm)).trans
        (congrArg (fun ρ : Measure Configuration => ρ A) (ordinaryRootOutputKernel_apply hL γ).symm)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    ext A hA
    rw [cyclicOrdinarySectorCoupling, dite_eq_right hn,
      Measure.map_dirac' measurable_snd, Measure.bind_apply hA (Kernel.aemeasurable _)]
    have he : ∀ᵐ γ ∂C, ordinaryRootOutputKernel hL γ = Measure.dirac Configuration.empty := by
      filter_upwards [ae_cond_mem (measurableSet_countWindowSector L n)
        (μ := (P : Measure Configuration))] with γ hγ
      exact ordinaryRootOutputKernel_count_zero hL γ (hγ.trans hn0)
    rw [lintegral_congr_ae (he.mono fun γ hγ => congrArg (fun ρ : Measure Configuration => ρ A) hγ)]
    simp [measure_univ]

/-- The explicit source coupling, mixing fixed-count samplings by their
original process probabilities and assigning `(empty,empty)` at count zero. -/
def cyclicOrdinaryCoupling (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L) :
    Measure (Configuration × Configuration) :=
  Measure.sum fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
    cyclicOrdinarySectorCoupling P β hL n

theorem cyclicOrdinaryCoupling_probability (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) : IsProbabilityMeasure (cyclicOrdinaryCoupling P β hL) := by
  constructor
  rw [cyclicOrdinaryCoupling, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hp (n : ℕ) : cyclicOrdinarySectorCoupling P β hL n univ = 1 :=
    (cyclicOrdinarySectorCoupling_probability P hβ hL n).measure_univ
  simp_rw [hp, mul_one]
  exact tsum_countWindowSector P L

theorem cyclicOrdinaryCoupling_fst (P : PointProcess) {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) :
    (cyclicOrdinaryCoupling P β hL).map Prod.fst = cyclicRootedCandidateLaw P β hL := by
  rw [cyclicOrdinaryCoupling, cyclicRootedCandidateLaw,
    Measure.map_sum measurable_fst.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    cyclicOrdinarySectorCoupling_fst P hβ hL n]

/-- Probability packaging of the actual same-rank source coupling. -/
def cyclicOrdinaryCouplingProbability (P : PointProcess) {β : ℝ} (hβ : 0 < β)
    {L : ℝ} (hL : 0 < L) : ProbabilityMeasure (Configuration × Configuration) :=
  ⟨cyclicOrdinaryCoupling P β hL, cyclicOrdinaryCoupling_probability P hβ hL⟩

/-- Count conditioning reconstructs the original process exactly, including
all zero-weight count events. -/
theorem sum_countWindowSector_smul_cond (P : PointProcess) (L : ℝ) :
    (Measure.sum fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
      ((P : Measure Configuration)[|countWindowSector L n])) = (P : Measure Configuration) := by
  have he (n : ℕ) : (P : Measure Configuration) (countWindowSector L n) •
      ((P : Measure Configuration)[|countWindowSector L n]) =
      (P : Measure Configuration).restrict (countWindowSector L n) := by
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul, mul_comm,
      cond_mul_eq_inter (measurableSet_countWindowSector L n), Measure.restrict_apply hA,
      inter_comm]
  simp_rw [he]
  have hd : Pairwise (fun i j => Disjoint (countWindowSector L i) (countWindowSector L j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro γ hi hj
    exact hij (hi.symm.trans hj)
  rw [← Measure.restrict_iUnion hd (measurableSet_countWindowSector L)]
  have hu : (⋃ n : ℕ, countWindowSector L n) = univ := by
    ext γ
    simp [countWindowSector]
  rw [hu, Measure.restrict_univ]

/-- The second marginal of the explicit source coupling is exactly the
ordinary rooted law (87), with its original uniform-count normalisation. -/
theorem cyclicOrdinaryCoupling_snd {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {β L : ℝ} (hL : 0 < L) :
    (cyclicOrdinaryCoupling P β hL).map Prod.snd = ordinaryRootedLaw P L hL := by
  rw [cyclicOrdinaryCoupling, Measure.map_sum measurable_snd.aemeasurable]
  have he (n : ℕ) : ((P : Measure Configuration) (countWindowSector L n) •
      cyclicOrdinarySectorCoupling P β hL n).map Prod.snd =
      (P : Measure Configuration) (countWindowSector L n) •
        (ordinaryRootOutputKernel hL ∘ₘ ((P : Measure Configuration)[|countWindowSector L n])) := by
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    by_cases hp : (P : Measure Configuration) (countWindowSector L n) = 0
    · simp [hp]
    · rw [cyclicOrdinarySectorCoupling_snd P hL n hp]
      by_cases hn : 0 < n
      · exact (averagedNeutralSectorLaw_ae_simplePeriodSector hI hs hL n hn).mono
          fun ζ hζ _ => hζ
      · exact ae_of_all _ fun _ h => (hn h).elim
  simp_rw [he]
  rw [← ordinaryRootOutputKernel_comp P hL]
  conv_rhs => rw [← sum_countWindowSector_smul_cond P L]
  rw [Measure.bind_sum _ _ (Kernel.measurable _).aemeasurable]
  congr 1
  funext n
  exact (Measure.comp_smul (κ := ordinaryRootOutputKernel hL)
    (μ := ((P : Measure Configuration)[|countWindowSector L n]))
    ((P : Measure Configuration) (countWindowSector L n))).symm

end
end SineBetaDLR
end
