module

public import SineBetaDLR.CyclicRootedCandidateLaw
public import SineBetaDLR.CountConcentration
public import SineBetaDLR.VagueCountTightness
public import SineBetaDLR.VagueLocalConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

local instance instVagueTopologyCyclicSeam : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Failure of exact agreement on the compact window inspected by a local test. -/
def cyclicSeamDisagreement (R : ℝ) : Set (Configuration × Configuration) :=
  {p | p.1.restrict (Icc (-R) R) measurableSet_Icc ≠
    p.2.restrict (Icc (-R) R) measurableSet_Icc}

theorem measurableSet_cyclicSeamDisagreement (R : ℝ) :
    MeasurableSet (cyclicSeamDisagreement R) :=
  (measurableSet_eq_fun
    ((Configuration.measurable_restrict measurableSet_Icc).comp measurable_fst)
    ((Configuration.measurable_restrict measurableSet_Icc).comp measurable_snd)).compl

/-- The deterministic same-sampling identity (90), using the actual sorted
coordinates and the reduced periodic count. -/
theorem cyclicOrdinaryRankPair_restrict_eq {n : ℕ} [NeZero n]
    (γ : Configuration) (hγ : γ ∈ simplePeriodSector n) (J : Fin n)
    {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n) {k : ℕ}
    (hJ : J ∉ badCutRootRanks n k)
    (hc : (cyclicOrdinaryRankPair n (γ,J)).1.count (Icc (-R) R) ≤ k) :
    cyclicOrdinaryRankPair n (γ,J) ∉ cyclicSeamDisagreement R := by
  have hbox : ∀ i, sortedCoordinates n γ i ∈ Ico (0 : ℝ) n := fun i =>
    ⟨(sortedCoordinates_mem γ measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2 i).1.le,
      (sortedCoordinates_mem γ measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2 i).2⟩
  have hcut := (not_mem_badCutRootRanks_iff J).mp hJ
  have hroot := periodicGapRoot_rootedCyclicGaps γ hγ J
  change ¬ (cyclicOrdinaryRankPair n (γ,J)).1.restrict _ _ ≠
    (cyclicOrdinaryRankPair n (γ,J)).2.restrict _ _
  apply not_not.mpr
  change (periodicGapRoot n (rootedCyclicGaps γ J)).restrict _ _ =
    (Configuration.reducedRoot (γ, sortedCoordinates n γ J)).restrict _ _
  rw [hroot]
  have he := reducedRoot_periodicOfTuple_restrict_eq (Nat.pos_of_ne_zero (NeZero.ne n))
    _ (strictMono_sortedCoordinates n γ) hbox J hR hnR hcut.1 hcut.2
      (show (Configuration.reducedRoot
        (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
          (sortedCoordinates n γ), sortedCoordinates n γ J)).count (Icc (-R) R) ≤ k by
        simpa only [cyclicOrdinaryRankPair, hroot] using hc)
  rw [ofTuple_sortedCoordinates γ measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2] at he
  exact he

/-- The sector disagreement event is contained in the cut ranks or a large
cyclic local count, exactly as in (89)–(92). -/
theorem measure_cyclicSeamDisagreement_sector_le (P : PointProcess) {β L R : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hR : 0 ≤ R) (n k : ℕ)
    (hnR : 2 * R < n)
    (hsector : ∀ᵐ γ ∂averagedNeutralSectorLaw P β hL n, γ ∈ simplePeriodSector n) :
    cyclicOrdinarySectorCoupling P β hL n (cyclicSeamDisagreement R) ≤
      cyclicRootedCandidateSector P β hL n {η | k < η.count (Icc (-R) R)} +
        ((2 * (k + 1) : ℕ) : ℝ≥0∞) / n := by
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  let : NeZero n := ⟨hn.ne'⟩
  let μ := averagedNeutralSectorLaw P β hL n
  let ν := uniformRootRankMeasure n
  let := averagedNeutralSectorLaw_probability P hβ hL n
  let := uniformRootRankMeasure_probability hn
  have hpair := measurable_cyclicOrdinaryRankPair n
  have htail : MeasurableSet {η : Configuration | k < η.count (Icc (-R) R)} :=
    measurableSet_lt measurable_const (Configuration.measurable_count measurableSet_Icc)
  have hsec : ∀ᵐ p ∂μ.prod ν, p.1 ∈ simplePeriodSector n := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_simplePeriodSector n).preimage measurable_fst)).mpr
    exact hsector.mono fun γ hγ => ae_of_all _ fun _ => hγ
  have hsub : (cyclicOrdinaryRankPair n ⁻¹' cyclicSeamDisagreement R) ≤ᵐ[μ.prod ν]
      (Prod.snd ⁻¹' (badCutRootRanks n k : Set (Fin n))) ∪
        ((Prod.fst ∘ cyclicOrdinaryRankPair n) ⁻¹' {η | k < η.count (Icc (-R) R)}) := by
    filter_upwards [hsec] with p hp
    intro hdis
    by_cases hcut : p.2 ∈ badCutRootRanks n k
    · exact Or.inl hcut
    · right
      by_contra hc
      exact (cyclicOrdinaryRankPair_restrict_eq p.1 hp p.2 hR hnR hcut
        (le_of_not_gt hc)) hdis
  have hfst := congrArg (fun ρ : Measure Configuration => ρ {η | k < η.count (Icc (-R) R)})
    (cyclicOrdinarySectorCoupling_fst P hβ hL n)
  rw [Measure.map_apply measurable_fst htail] at hfst
  unfold cyclicOrdinarySectorCoupling at hfst ⊢
  rw [dite_eq_left hn] at hfst ⊢
  rw [Measure.map_apply hpair (measurableSet_cyclicSeamDisagreement R)]
  calc
    _ ≤ (μ.prod ν) ((Prod.snd ⁻¹' (badCutRootRanks n k : Set (Fin n))) ∪
        ((Prod.fst ∘ cyclicOrdinaryRankPair n) ⁻¹' {η | k < η.count (Icc (-R) R)})) :=
      measure_mono_ae hsub
    _ ≤ (μ.prod ν) (Prod.snd ⁻¹' (badCutRootRanks n k : Set (Fin n))) +
        (μ.prod ν) ((Prod.fst ∘ cyclicOrdinaryRankPair n) ⁻¹' {η | k < η.count (Icc (-R) R)}) :=
      measure_union_le _ _
    _ ≤ _ := by
      have hsecond : (μ.prod ν)
          ((Prod.fst ∘ cyclicOrdinaryRankPair n) ⁻¹' {η | k < η.count (Icc (-R) R)}) =
          cyclicRootedCandidateSector P β hL n {η | k < η.count (Icc (-R) R)} := by
        rw [Measure.map_apply hpair (htail.preimage measurable_fst)] at hfst
        exact hfst
      rw [hsecond]
      have hfirst : (μ.prod ν) (Prod.snd ⁻¹' (badCutRootRanks n k : Set (Fin n))) =
          uniformRootRankMeasure n (badCutRootRanks n k : Set (Fin n)) := by
        rw [← Measure.map_apply measurable_snd (badCutRootRanks n k).measurableSet,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [hfirst, add_comm]
      exact add_le_add_right (uniformRootRankMeasure_badCutRootRanks_le n k) _

/-- The union bound in Lemma 8.5 with the actual count weights and exact
same-sampling coupling. -/
theorem cyclicOrdinaryCoupling_disagreement_le {P : PointProcess}
    (hI : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {β L R : ℝ} (hβ : 0 < β) (hL : 0 < L) (hR : 0 ≤ R)
    (hLR : 2 * R < L / 2) (k : ℕ) :
    cyclicOrdinaryCoupling P β hL (cyclicSeamDisagreement R) ≤
      (P : Measure Configuration) {γ | badCountSector L γ} +
        cyclicRootedCandidateLaw P β hL {η | k < η.count (Icc (-R) R)} +
          ENNReal.ofReal (4 * (k + 1 : ℕ) / L) := by
  let b : ℕ → ℝ≥0∞ := fun n => if (n : ℝ) < L / 2 ∨ 2 * L < (n : ℝ) then 1 else 0
  let C := ENNReal.ofReal (4 * (k + 1 : ℕ) / L)
  have htail : MeasurableSet {η : Configuration | k < η.count (Icc (-R) R)} :=
    measurableSet_lt measurable_const (Configuration.measurable_count measurableSet_Icc)
  have hb (n : ℕ) : cyclicOrdinarySectorCoupling P β hL n (cyclicSeamDisagreement R) ≤
      b n + cyclicRootedCandidateSector P β hL n {η | k < η.count (Icc (-R) R)} + C := by
    by_cases hbad : (n : ℝ) < L / 2 ∨ 2 * L < (n : ℝ)
    · have := cyclicOrdinarySectorCoupling_probability P hβ hL n
      have hm : cyclicOrdinarySectorCoupling P β hL n (cyclicSeamDisagreement R) ≤ 1 := by
        simpa using (measure_mono (subset_univ (cyclicSeamDisagreement R)) :
          cyclicOrdinarySectorCoupling P β hL n (cyclicSeamDisagreement R) ≤
            cyclicOrdinarySectorCoupling P β hL n univ)
      exact hm.trans (by simp only [b, ite_eq_left hbad]; exact le_add_of_nonneg_right bot_le |>.trans (le_add_of_nonneg_right bot_le))
    · have hlo : L / 2 ≤ (n : ℝ) := le_of_not_gt (fun h => hbad (Or.inl h))
      have hnR : 2 * R < (n : ℝ) := hLR.trans_le hlo
      have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      have hcut : ((2 * (k + 1) : ℕ) : ℝ≥0∞) / n ≤ C := by
        rw [← ENNReal.ofReal_natCast (2 * (k + 1)), ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) hL).mpr
        push_cast
        nlinarith
      simpa only [b, ite_eq_right hbad, zero_add] using
        (measure_cyclicSeamDisagreement_sector_le P hβ hL hR n k hnR
          (averagedNeutralSectorLaw_ae_simplePeriodSector hI hs hL n hn)).trans
          (add_le_add_right hcut _)
  have hbsum : (∑' n : ℕ, (P : Measure Configuration) (countWindowSector L n) * b n) =
      (P : Measure Configuration) {γ | badCountSector L γ} := by
    rw [tsum_countWindowSector_mul, ← lintegral_indicator_one (measurableSet_badCountSector L)]
    apply lintegral_congr
    intro γ
    simp only [b, badCountSector, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have htsum : (∑' n : ℕ, (P : Measure Configuration) (countWindowSector L n) *
      cyclicRootedCandidateSector P β hL n {η | k < η.count (Icc (-R) R)}) =
      cyclicRootedCandidateLaw P β hL {η | k < η.count (Icc (-R) R)} := by
    rw [cyclicRootedCandidateLaw, Measure.sum_apply _ htail]
    simp only [Measure.smul_apply, smul_eq_mul]
  have hCsum : (∑' n : ℕ, (P : Measure Configuration) (countWindowSector L n) * C) = C := by
    rw [ENNReal.tsum_mul_right, tsum_countWindowSector, one_mul]
  rw [cyclicOrdinaryCoupling, Measure.sum_apply _ (measurableSet_cyclicSeamDisagreement R)]
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑' n : ℕ, (P : Measure Configuration) (countWindowSector L n) *
        (b n + cyclicRootedCandidateSector P β hL n {η | k < η.count (Icc (-R) R)} + C) :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul' (le_refl _) (hb n)
    _ = _ := by
      simp_rw [mul_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_add, hbsum, htsum, hCsum]

/-- The local count-tail consequence of tightness used in (88). -/
def CyclicCandidateLocalCountTightAlong {ι : Type*} (l : Filter ι)
    (P : PointProcess) (β : ℝ) (L : ι → ℝ) (hL : ∀ i, 0 < L i) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ δ : ℝ≥0∞, 0 < δ → ∃ k : ℕ,
    ∀ᶠ i in l, cyclicRootedCandidateLaw P β (hL i) {η | k < η.count (Icc (-R) R)} ≤ δ

/-- Equation (92): tight cyclic local counts and diverging observation lengths
remove the cyclic seam in probability under the actual source coupling. -/
theorem cyclicOrdinaryCoupling_disagreement_tendsto_zero {ι : Type*} {l : Filter ι}
    {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop)
    (htight : CyclicCandidateLocalCountTightAlong l P β L hL)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun i => cyclicOrdinaryCoupling P β (hL i) (cyclicSeamDisagreement R)) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hquarter : 0 < (δ / 2) / 2 := ENNReal.half_pos hhalf.ne'
  obtain ⟨k, hk⟩ := htight R hR (δ / 2) hhalf
  have hbad := (measure_badCountSector_tendsto_zero hV).comp hLength
  have hbadsmall := ENNReal.tendsto_nhds_zero.mp hbad ((δ / 2) / 2) hquarter
  have hcut : Tendsto (fun i => ENNReal.ofReal (4 * (k + 1 : ℕ) / L i)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (hLength.const_div_atTop (4 * ((k + 1 : ℕ) : ℝ)))
  have hcutsmall := ENNReal.tendsto_nhds_zero.mp hcut ((δ / 2) / 2) hquarter
  have hlarge : ∀ᶠ i in l, 2 * R < L i / 2 :=
    (hLength.eventually (eventually_gt_atTop (4 * R))).mono fun i hi => by linarith
  filter_upwards [hk, hbadsmall, hcutsmall, hlarge] with i hiTail hiBad hiCut hiLarge
  apply (cyclicOrdinaryCoupling_disagreement_le hI hs hβ (hL i) hR hiLarge k).trans
  apply (add_le_add (add_le_add hiBad hiTail) hiCut).trans_eq
  calc
    (δ / 2) / 2 + δ / 2 + (δ / 2) / 2 = (δ / 2) / 2 + (δ / 2) / 2 + δ / 2 := by ac_rfl
    _ = δ := by rw [ENNReal.add_halves, ENNReal.add_halves]

/-- A local observable reads only the stated compact interval. -/
def LocalOnIcc (R : ℝ) (F : Configuration → ℝ) : Prop :=
  ∀ γ η : Configuration, γ.restrict (Icc (-R) R) measurableSet_Icc =
    η.restrict (Icc (-R) R) measurableSet_Icc → F γ = F η

/-- The final estimate in Lemma 8.5 for every bounded Borel local observable. -/
theorem integral_cyclicRootedCandidate_sub_ordinary_le {P : PointProcess}
    (hI : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {β L R M : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {F : Configuration → ℝ} (hF : Measurable F) (hFb : ∀ γ, ‖F γ‖ ≤ M)
    (hlocal : LocalOnIcc R F) :
    |(∫ η, F η ∂cyclicRootedCandidateLaw P β hL) - ∫ η, F η ∂ordinaryRootedLaw P L hL| ≤
      2 * M * (cyclicOrdinaryCoupling P β hL (cyclicSeamDisagreement R)).toReal := by
  let π := cyclicOrdinaryCoupling P β hL
  let := cyclicOrdinaryCoupling_probability P hβ hL
  have h1 : Integrable (fun p : Configuration × Configuration => F p.1) π :=
    Integrable.of_bound (hF.comp measurable_fst).aestronglyMeasurable M (ae_of_all _ fun p => hFb p.1)
  have h2 : Integrable (fun p : Configuration × Configuration => F p.2) π :=
    Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable M (ae_of_all _ fun p => hFb p.2)
  have hdis := measurableSet_cyclicSeamDisagreement R
  have hmajor : Integrable ((cyclicSeamDisagreement R).indicator
      (fun _ : Configuration × Configuration => 2 * M)) π := (integrable_const _).indicator hdis
  have hbound (p : Configuration × Configuration) :
      |F p.1 - F p.2| ≤ (cyclicSeamDisagreement R).indicator (fun _ => 2 * M) p := by
    by_cases hp : p ∈ cyclicSeamDisagreement R
    · rw [indicator_of_mem hp]
      calc
        _ ≤ |F p.1| + |F p.2| := abs_sub _ _
        _ ≤ M + M := add_le_add (by simpa only [Real.norm_eq_abs] using hFb p.1)
          (by simpa only [Real.norm_eq_abs] using hFb p.2)
        _ = 2 * M := by ring
    · have he : F p.1 = F p.2 := hlocal _ _ (not_not.mp hp)
      simp [indicator_of_notMem hp, he]
  rw [← cyclicOrdinaryCoupling_fst P hβ hL, ← cyclicOrdinaryCoupling_snd hI hs hL,
    integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable,
    ← integral_sub h1 h2]
  calc
    _ ≤ ∫ p, |F p.1 - F p.2| ∂π := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun p : Configuration × Configuration => F p.1 - F p.2)
    _ ≤ ∫ p, (cyclicSeamDisagreement R).indicator (fun _ => 2 * M) p ∂π :=
      integral_mono (h1.sub h2).abs hmajor hbound
    _ = _ := by
      rw [integral_indicator_const (2 * M) hdis]
      simp only [measureReal_def, smul_eq_mul, mul_comm]
      rfl

/-- Agreement of restrictions identifies every supported compact test integral. -/
theorem vagueCoordinates_eq_of_restrict_eq {γ η : Configuration}
    (f : Configuration.VagueTest) {R : ℝ}
    (hsupp : Function.support f.val ⊆ Icc (-R) R)
    (he : γ.restrict (Icc (-R) R) measurableSet_Icc =
      η.restrict (Icc (-R) R) measurableSet_Icc) :
    Configuration.vagueCoordinates γ f = Configuration.vagueCoordinates η f := by
  have hz : ∀ x ∉ Icc (-R) R, f.val x = 0 :=
    fun x hx => Function.notMem_support.mp (fun h => hx (hsupp h))
  change (∫ x, f.val x ∂γ.measure) = ∫ x, f.val x ∂η.measure
  calc
    _ = ∫ x in Icc (-R) R, f.val x ∂γ.measure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ x in Icc (-R) R, f.val x ∂η.measure :=
      congrArg (fun ζ : Configuration => ∫ x, f.val x ∂ζ.measure) he
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hz

private theorem vagueTest_support_subset_Icc (f : Configuration.VagueTest) :
    ∃ R : ℝ, 0 ≤ R ∧ Function.support f.val ⊆ Icc (-R) R := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp f.property.2.isBounded
  refine ⟨|r|, abs_nonneg _, ?_⟩
  intro x hx
  have hb := hr x (subset_tsupport f.val hx)
  have hxr : |x| ≤ r := by simpa only [Real.norm_eq_abs] using hb
  have habs : |x| ≤ |r| := hxr.trans (le_abs_self r)
  exact abs_le.mp habs

/-- The seam probability estimate gives closeness in probability of every
compactly supported vague test under the actual coupling. -/
theorem cyclicOrdinaryCoupling_vagueTest_closeness {ι : Type*} {l : Filter ι}
    {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop)
    (htight : CyclicCandidateLocalCountTightAlong l P β L hL)
    (f : Configuration.VagueTest) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => cyclicOrdinaryCoupling P β (hL i)
      {p | ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|})
        l (𝓝 0) := by
  obtain ⟨R, hR, hsup⟩ := vagueTest_support_subset_Icc f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cyclicOrdinaryCoupling_disagreement_tendsto_zero hI hs hV hβ hL hLength htight hR)
    (fun _ => bot_le)
  intro i
  apply measure_mono
  intro p hp he
  have hv := vagueCoordinates_eq_of_restrict_eq f hsup he
  change ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f| at hp
  rw [hv, sub_self, abs_zero] at hp
  exact (not_lt_of_ge hε.le) hp

/-- Weak convergence of the cyclic candidate laws supplies (88) automatically. -/
theorem cyclicCandidateLocalCountTightAlong_of_tendsto {ι : Type*} {l : Filter ι}
    (P : PointProcess) {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (Q : PointProcess)
    (hweak : Tendsto (fun i => cyclicRootedCandidateProcess P hβ (hL i)) l (𝓝 Q)) :
    CyclicCandidateLocalCountTightAlong l P β L hL := by
  intro R _ δ hδ
  obtain ⟨k, hk⟩ := eventually_count_Icc_lt_of_vagueWeakConvergence hweak R hδ
  exact ⟨k, hk.mono fun i hi => hi.le⟩

/-- Removing the cyclic seam preserves the weak limit of the actual laws.
The coupling, both marginals, and its local agreement are all constructed. -/
theorem ordinaryRootedProcess_tendsto_of_cyclic {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop) (Q : PointProcess)
    (hweak : Tendsto (fun i => cyclicRootedCandidateProcess P hβ (hL i)) l (𝓝 Q)) :
    Tendsto (fun i => ordinaryRootedProcess P (hL i)) l (𝓝 Q) := by
  let π := fun i => cyclicOrdinaryCouplingProbability P hβ (hL i)
  have hfst (i : ι) : (π i).map Prod.fst = cyclicRootedCandidateProcess P hβ (hL i) := by
    apply Subtype.ext
    exact cyclicOrdinaryCoupling_fst P hβ (hL i)
  have hsnd (i : ι) : (π i).map Prod.snd = ordinaryRootedProcess P (hL i) := by
    apply Subtype.ext
    exact cyclicOrdinaryCoupling_snd hI hs (hL i)
  have htight := cyclicCandidateLocalCountTightAlong_of_tendsto P hβ hL Q hweak
  have hout := tendsto_vague_snd_of_fst_of_test_closeness π Q
    (by simpa only [hfst] using hweak)
    (fun f ε hε => cyclicOrdinaryCoupling_vagueTest_closeness hI hs hV hβ hL hLength htight f hε)
  simpa only [hsnd] using hout

/-- Lemma 8.5, equation (86), for the exact source laws. Continuity of the
observable is unnecessary once locality and bounded Borel measurability hold. -/
theorem integral_cyclicRootedCandidate_sub_ordinary_tendsto_zero {ι : Type*} {l : Filter ι}
    {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop)
    (htight : CyclicCandidateLocalCountTightAlong l P β L hL)
    {R M : ℝ} (hR : 0 ≤ R) {F : Configuration → ℝ} (hF : Measurable F)
    (hFb : ∀ γ, ‖F γ‖ ≤ M) (hlocal : LocalOnIcc R F) :
    Tendsto (fun i => (∫ η, F η ∂cyclicRootedCandidateLaw P β (hL i)) -
      ∫ η, F η ∂ordinaryRootedLaw P (L i) (hL i)) l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hdis := cyclicOrdinaryCoupling_disagreement_tendsto_zero hI hs hV hβ hL hLength htight hR
  have hreal : Tendsto (fun i =>
      (cyclicOrdinaryCoupling P β (hL i) (cyclicSeamDisagreement R)).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdis
  have hbound := hreal.const_mul (2 * M)
  simp only [mul_zero] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => abs_nonneg _) (fun i => integral_cyclicRootedCandidate_sub_ordinary_le hI hs hβ (hL i) hF hFb hlocal)

/-- Equation (86) with tightness discharged by the cyclic weak limit (84). -/
theorem integral_cyclicRootedCandidate_sub_ordinary_tendsto_zero_of_cyclic
    {ι : Type*} {l : Filter ι} {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop) (Q : PointProcess)
    (hweak : Tendsto (fun i => cyclicRootedCandidateProcess P hβ (hL i)) l (𝓝 Q))
    {R M : ℝ} (hR : 0 ≤ R) {F : Configuration → ℝ} (hF : Measurable F)
    (hFb : ∀ γ, ‖F γ‖ ≤ M) (hlocal : LocalOnIcc R F) :
    Tendsto (fun i => (∫ η, F η ∂cyclicRootedCandidateLaw P β (hL i)) -
      ∫ η, F η ∂ordinaryRootedLaw P (L i) (hL i)) l (𝓝 0) :=
  integral_cyclicRootedCandidate_sub_ordinary_tendsto_zero hI hs hV hβ hL hLength
    (cyclicCandidateLocalCountTightAlong_of_tendsto P hβ hL Q hweak) hR hF hFb hlocal

/-- Lemma 8.5 in its stated bounded local continuous-test form. -/
theorem cyclicRootedCandidate_sub_ordinary_local_tendsto_zero
    {ι : Type*} {l : Filter ι} {P : PointProcess} (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P)
    {β : ℝ} (hβ : 0 < β) {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hLength : Tendsto L l atTop) (Q : PointProcess)
    (hweak : Tendsto (fun i => cyclicRootedCandidateProcess P hβ (hL i)) l (𝓝 Q))
    {F : Configuration → ℝ} (hFc : Continuous F) (hFb : Bornology.IsBounded (range F))
    {R : ℝ} (hR : 0 ≤ R) (hlocal : LocalOnIcc R F) :
    Tendsto (fun i => (∫ η, F η ∂cyclicRootedCandidateLaw P β (hL i)) -
      ∫ η, F η ∂ordinaryRootedLaw P (L i) (hL i)) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hFb
  exact integral_cyclicRootedCandidate_sub_ordinary_tendsto_zero_of_cyclic hI hs hV hβ
    hL hLength Q hweak hR hFc.measurable (fun γ => hM _ (mem_range_self γ)) hlocal

end
end SineBetaDLR
end
