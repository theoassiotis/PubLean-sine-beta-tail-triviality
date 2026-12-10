module

public import SineBetaDLR.FixedSectorAveraging
public import SineBetaDLR.CircularArcVarianceFromCumulative
public import SineBetaDLR.CyclicGapSectorTransport
public import SineBetaDLR.CircularGapPalmLaw
public import SineBetaDLR.CountConcentration

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The averaged candidate gap law `ρ_{L,n}` in (65). -/
def averagedNeutralGapLaw (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L)
    (n : ℕ) [NeZero n] : Measure (Fin n → ℝ) :=
  rootedCyclicGapLaw n (averagedNeutralSectorLaw P β hL n)

theorem averagedNeutralGapLaw_probability (P : PointProcess) {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) (n : ℕ) [NeZero n] : IsProbabilityMeasure (averagedNeutralGapLaw P β hL n) := by
  have : IsProbabilityMeasure (averagedNeutralSectorLaw P β hL n) :=
    averagedNeutralSectorLaw_probability P hβ hL n
  unfold averagedNeutralGapLaw
  infer_instance

theorem klDiv_averagedNeutralGapLaw_le (P : PointProcess) {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) (n : ℕ) [NeZero n] :
    klDiv (averagedNeutralGapLaw P β hL n) (circularCyclicGapLaw β n) ≤
      klDiv (averagedNeutralSectorLaw P β hL n) (periodicGibbsConfigurationLaw β n) := by
  have : IsProbabilityMeasure (averagedNeutralSectorLaw P β hL n) :=
    averagedNeutralSectorLaw_probability P hβ hL n
  have : IsProbabilityMeasure (periodicGibbsConfigurationLaw β n) :=
    periodicGibbsConfigurationLaw_probability hβ n
  exact klDiv_rootedCyclicGapLaw_le n _ _

/-- Equations (64) and (66), with the positive sectors indexed by `j+1`. -/
theorem CanonicalDLR.tsum_weighted_klDiv_averagedNeutralGapLaw_le {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
      klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) ≤
      circularConditionalEntropy P β hL r n := by
  calc
    _ ≤ ∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
        klDiv (averagedNeutralSectorLaw P β hL (j+1)) (periodicGibbsConfigurationLaw β (j+1)) :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (klDiv_averagedNeutralGapLaw_le P hD.1 hL (j+1))
    _ ≤ ∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j) *
        klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) :=
      ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => j+1) Nat.succ_injective
        (fun j => (P : Measure Configuration) (countWindowSector L j) *
          klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j))
    _ ≤ _ := hD.tsum_weighted_klDiv_averagedNeutralSectorLaw_le hL hr hn hCount

/-- The exact coupling conclusion (75) for the circular reference gap law.
The finite-potential above-tangent input implies this bound through the
checked circular Gibbs density and the compact-domain Moreau passage. -/
def CircularGapBregmanTransport (β : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ ρ : Measure (Fin n → ℝ), IsProbabilityMeasure ρ →
      ρ ≪ circularCyclicGapLaw β n → klDiv ρ (circularCyclicGapLaw β n) < ⊤ →
      ∃ π : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure π ∧
        π.fst = circularCyclicGapLaw β n ∧ π.snd = ρ ∧
        CyclicGapBregmanCouplingBound β π (klDiv ρ (circularCyclicGapLaw β n))

/-- Finite set of good positive sectors, indexed by the predecessor of
their count. It includes the lower bound `n ≥ 3` from Lemma 8.3. -/
def goodCyclicGapSectors (L : ℝ) : Finset ℕ :=
  (Finset.range (⌈2*L⌉₊ + 1)).filter fun j =>
    3 ≤ j+1 ∧ L/2 ≤ ((j+1 : ℕ) : ℝ) ∧ ((j+1 : ℕ) : ℝ) ≤ 2*L

theorem mem_goodCyclicGapSectors_iff {L : ℝ} {j : ℕ} : j ∈ goodCyclicGapSectors L ↔
    3 ≤ j+1 ∧ L/2 ≤ ((j+1 : ℕ) : ℝ) ∧ ((j+1 : ℕ) : ℝ) ≤ 2*L := by
  rw [goodCyclicGapSectors, Finset.mem_filter, Finset.mem_range, and_iff_right_of_imp]
  intro hj
  apply Nat.lt_succ_of_le
  have hc : (j : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ j)
  exact_mod_cast hc.trans (hj.2.2.trans (Nat.le_ceil (2*L)))

theorem biUnion_goodCyclicGapSectors (L : ℝ) :
    (⋃ j ∈ goodCyclicGapSectors L, countWindowSector L (j+1)) =
      {γ : Configuration | goodCountSector L γ} := by
  ext γ
  constructor
  · intro hγ
    obtain ⟨j,hj,hCount⟩ := mem_iUnion₂.mp hγ
    change γ.count (box L) = j+1 at hCount
    change 3 ≤ γ.count (box L) ∧ L/2 ≤ (γ.count (box L) : ℝ) ∧ (γ.count (box L) : ℝ) ≤ 2*L
    rw [hCount]
    exact mem_goodCyclicGapSectors_iff.mp hj
  · intro hγ
    let j := γ.count (box L)-1
    have hc : γ.count (box L) = j+1 := by dsimp only [j]; have := hγ.1; omega
    have hj : j ∈ goodCyclicGapSectors L := by
      rw [mem_goodCyclicGapSectors_iff, ← hc]
      exact hγ
    exact mem_iUnion₂.mpr ⟨j,hj,hc⟩

theorem sum_goodCyclicGapSectors_eq (P : PointProcess) (L : ℝ) :
    (∑ j ∈ goodCyclicGapSectors L, (P : Measure Configuration) (countWindowSector L (j+1))) =
      (P : Measure Configuration) {γ | goodCountSector L γ} := by
  have hD : (↑(goodCyclicGapSectors L) : Set ℕ).PairwiseDisjoint
      (fun j => countWindowSector L (j+1)) := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro γ ha hb
    change γ.count (box L) = a+1 at ha
    change γ.count (box L) = b+1 at hb
    exact hab (Nat.succ.inj (ha.symm.trans hb))
  rw [← measure_biUnion_finset hD (fun j _ => measurableSet_countWindowSector L (j+1)),
    biUnion_goodCyclicGapSectors]

/-- Positive-sector gap entropy with the factor needed in (77). -/
def normalizedNeutralGapEntropy (P : PointProcess) (β L : ℝ) : ℝ≥0∞ :=
  if hL : 0 < L then
    2 * (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
      klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) /
      ENNReal.ofReal (β * L)
  else 0

/-- The actual weighted gap entropy is `o(L)`. Only the cumulative
circular variance input is needed, since rotation supplies the arc bound. -/
theorem IsSolution.tendsto_normalizedNeutralGapEntropy
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ) (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    Tendsto (normalizedNeutralGapEntropy P β) atTop (𝓝 0) := by
  have hβ := hP.2.2.1
  have hVar := hV.linearCircularArcCountBound hβ
  have hE := hP.tendsto_normalized_circularConditionalEntropy hq hq₂ hV hVar r hr n hn hCount
  have hLimit := (ENNReal.continuous_ofReal.tendsto 0).comp
    (by simpa only [mul_zero] using hE.const_mul (2/β))
  simp only [Function.comp_def, ENNReal.ofReal_zero] at hLimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [normalizedNeutralGapEntropy, dite_eq_left hL, dite_eq_left hL]
  let H := circularConditionalEntropy P β hL (r L hL) (n L hL)
  have hFinite : H < ⊤ := hP.circularConditionalEntropy_lt_top hq hq₂ hL hV hVar
    (hr L hL) (hn L hL) (hCount L hL)
  have hS := hP.2.2.tsum_weighted_klDiv_averagedNeutralGapLaw_le hL (hr L hL) (hn L hL) (hCount L hL)
  apply (ENNReal.div_le_div_right (mul_le_mul' (le_refl 2) hS) _).trans_eq
  change (2 : ℝ≥0∞) * H / ENNReal.ofReal (β * L) = ENNReal.ofReal ((2 / β) * (H.toReal / L))
  conv_lhs => rw [← ENNReal.ofReal_toReal hFinite.ne]
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_div_of_pos (mul_pos hβ hL)]
  congr 1
  field_simp

/-- The circular Bregman transport applied to one finite-entropy sector. -/
theorem exists_neutralGapSector_coupling_of_finite {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hTransport : CircularGapBregmanTransport β)
    (j : ℕ) (hj : 3 ≤ j+1)
    (hKL : klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1)) < ⊤) :
    ∃ π : ProbabilityMeasure ((Fin (j+1) → ℝ) × (Fin (j+1) → ℝ)),
      π.toMeasure.fst = circularCyclicGapLaw β (j+1) ∧
      π.toMeasure.snd = averagedNeutralGapLaw P β hL (j+1) ∧
      CyclicGapBregmanCouplingBound (n := j+1) β π.toMeasure
        (klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) := by
  let ρ := averagedNeutralGapLaw P β hL (j+1)
  let μ := circularCyclicGapLaw β (j+1)
  have hProb : IsProbabilityMeasure ρ := averagedNeutralGapLaw_probability P hβ hL (j+1)
  have hAC : ρ ≪ μ := by
    by_contra h
    exact hKL.ne (klDiv_of_not_ac h)
  obtain ⟨π,hπ,hfst,hsnd,hB⟩ := hTransport (j+1) hj ρ hProb hAC hKL
  exact ⟨⟨π,hπ⟩,hfst,hsnd,hB⟩

/-- Finiteness of the weighted gap entropy gives finite entropy in every
positive-count sector, including zero-weight sectors with the reference convention. -/
theorem klDiv_averagedNeutralGapLaw_lt_top_of_weighted {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) {H : ℝ≥0∞}
    (hSum : (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
      klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) ≤ H)
    (hFinite : H < ⊤) (j : ℕ) :
    klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1)) < ⊤ := by
  let ρ := averagedNeutralGapLaw P β hL (j+1)
  let μ := circularCyclicGapLaw β (j+1)
  let m := (P : Measure Configuration) (countWindowSector L (j+1))
  have : IsProbabilityMeasure μ := circularCyclicGapLaw_probability hβ (j+1)
  change klDiv ρ μ < ⊤
  by_cases hm : m = 0
  · have he : ρ = μ := by
      unfold ρ μ averagedNeutralGapLaw circularCyclicGapLaw averagedNeutralSectorLaw
      rw [ite_eq_left (show (P : Measure Configuration) (countWindowSector L (j+1)) = 0 from hm)]
    rw [he, klDiv_self]
    exact ENNReal.zero_lt_top
  · have hWeight : m * klDiv ρ μ ≤ H :=
      (ENNReal.le_tsum (f := fun i : ℕ => (P : Measure Configuration) (countWindowSector L (i+1)) *
        klDiv (averagedNeutralGapLaw P β hL (i+1)) (circularCyclicGapLaw β (i+1))) j).trans hSum
    exact ENNReal.lt_top_of_mul_ne_top_right (hWeight.trans_lt hFinite).ne hm

/-- The actual probability coupling in one sector with `n ≥ 3`, given (75). -/
theorem CanonicalDLR.exists_neutralGapSector_coupling {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hTransport : CircularGapBregmanTransport β) (hFinite : circularConditionalEntropy P β hL r n < ⊤)
    (j : ℕ) (hj : 3 ≤ j+1) :
    ∃ π : ProbabilityMeasure ((Fin (j+1) → ℝ) × (Fin (j+1) → ℝ)),
      π.toMeasure.fst = circularCyclicGapLaw β (j+1) ∧
      π.toMeasure.snd = averagedNeutralGapLaw P β hL (j+1) ∧
      CyclicGapBregmanCouplingBound (n := j+1) β π.toMeasure
        (klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) := by
  exact exists_neutralGapSector_coupling_of_finite hD.1 hL hTransport j hj
    (klDiv_averagedNeutralGapLaw_lt_top_of_weighted hD.1 hL
      (hD.tsum_weighted_klDiv_averagedNeutralGapLaw_le hL hr hn hCount) hFinite j)

private theorem ae_gapPair_support {n : ℕ}
    {π : Measure ((Fin n → ℝ) × (Fin n → ℝ))} {μ ν : Measure (Fin n → ℝ)}
    (hfst : π.fst = μ) (hsnd : π.snd = ν)
    (hμ : ∀ᵐ x ∂μ, x ∈ positiveGapSimplex n) (hν : ∀ᵐ y ∂ν, y ∈ positiveGapSimplex n) :
    ∀ᵐ p ∂π, cyclicGapPairPositive p ∧
      (∑ j, p.1 j = (n : ℝ)) ∧ (∑ j, p.2 j = (n : ℝ)) := by
  have ha : ∀ᵐ x ∂π.fst, x ∈ positiveGapSimplex n := hfst ▸ hμ
  have hb : ∀ᵐ y ∂π.snd, y ∈ positiveGapSimplex n := hsnd ▸ hν
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hb] with p hp hq
  exact ⟨fun j => ⟨hp.1 j,hq.1 j⟩,hp.2,hq.2⟩

/-- The actual symmetrized sector couplings and their vanishing weighted
end-block discrepancy. Index `j` denotes the `j+1` particle sector. -/
structure CyclicGapTransportFamily (P : PointProcess) (β : ℝ) where
  law : (L : ℝ) → (j : ℕ) → ProbabilityMeasure ((Fin (j+1) → ℝ) × (Fin (j+1) → ℝ))
  fst_eq : ∀ L j, (law L j).toMeasure.fst = circularCyclicGapLaw β (j+1)
  snd_eq : ∀ L (hL : 0 < L) j, (law L j).toMeasure.snd = averagedNeutralGapLaw P β hL (j+1)
  block_tendsto : ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
    Tendsto (fun L : ℝ => ∑ j ∈ goodCyclicGapSectors L,
      (P : Measure Configuration) (countWindowSector L (j+1)) *
        (law L j).toMeasure {p | ∃ i ∈ cyclicGapEndBlock (n := j+1) k, ε < |p.2 i - p.1 i|})
        atTop (𝓝 0)

/-- Equation (80) follows from the weighted gap entropy limit and the
sectorwise above-tangent coupling. -/
theorem exists_cyclicGapTransportFamily_of_gapEntropy {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hB : CircularGapBregmanTransport β)
    (hFinite : ∀ (L : ℝ) (hL : 0 < L) (j : ℕ),
      klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1)) < ⊤)
    (hNorm : Tendsto (normalizedNeutralGapEntropy P β) atTop (𝓝 0)) :
    Nonempty (CyclicGapTransportFamily P β) := by
  let ref (j : ℕ) := circularCyclicGapLaw β (j+1)
  let cand (L : ℝ) (j : ℕ) := if hL : 0 < L then averagedNeutralGapLaw P β hL (j+1) else ref j
  let H (L : ℝ) (j : ℕ) := klDiv (cand L j) (ref j)
  let w (L : ℝ) (j : ℕ) := (P : Measure Configuration) (countWindowSector L (j+1))
  have (j : ℕ) : IsProbabilityMeasure (ref j) := circularCyclicGapLaw_probability hβ (j+1)
  have (L : ℝ) (j : ℕ) : IsProbabilityMeasure (cand L j) := by
    unfold cand
    split
    · exact averagedNeutralGapLaw_probability P hβ _ (j+1)
    · infer_instance
  have hRaw (L : ℝ) (j : ℕ) : ∃ π : ProbabilityMeasure ((Fin (j+1) → ℝ) × (Fin (j+1) → ℝ)),
      π.toMeasure.fst = ref j ∧ π.toMeasure.snd = cand L j ∧
      (j ∈ goodCyclicGapSectors L → CyclicGapBregmanCouplingBound (n := j+1) β π.toMeasure (H L j)) := by
    by_cases hj : j ∈ goodCyclicGapSectors L
    · have hG := mem_goodCyclicGapSectors_iff.mp hj
      have hjR : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
      have hL : 0 < L := by linarith [hG.2.2]
      obtain ⟨π, hfst, hsnd, hcost⟩ :=
        exists_neutralGapSector_coupling_of_finite hβ hL hB j hG.1 (hFinite L hL j)
      exact ⟨π,hfst,by simpa only [cand, dite_eq_left hL] using hsnd,
        fun _ => by simpa only [H, cand, dite_eq_left hL] using hcost⟩
    · exact ⟨⟨(ref j).prod (cand L j),inferInstance⟩, Measure.fst_prod, Measure.snd_prod,
        fun h => (hj h).elim⟩
  choose π hfst hsnd hcost using hRaw
  have hRefInvar (j : ℕ) (i : Fin (j+1)) : (ref j).map (cyclicGapRotate i) = ref j :=
    rootedCyclicGapLaw_invariant (j+1) _ i
  have hCandInvar (L : ℝ) (j : ℕ) (i : Fin (j+1)) :
      (cand L j).map (cyclicGapRotate i) = cand L j := by
    unfold cand
    split
    · exact rootedCyclicGapLaw_invariant (j+1) _ i
    · exact hRefInvar j i
  have hRefSupp (j : ℕ) : ∀ᵐ x ∂ref j, x ∈ positiveGapSimplex (j+1) :=
    rootedCyclicGapLaw_ae_mem_simplex (j+1) _
  have hCandSupp (L : ℝ) (j : ℕ) : ∀ᵐ x ∂cand L j, x ∈ positiveGapSimplex (j+1) := by
    unfold cand
    split
    · exact rootedCyclicGapLaw_ae_mem_simplex (j+1) _
    · exact hRefSupp j
  have hH : Tendsto (fun L : ℝ => 2 * (∑' j, w L j * H L j) / ENNReal.ofReal (β * L)) atTop (𝓝 0) := by
    apply hNorm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [normalizedNeutralGapEntropy, dite_eq_left hL, w, H, cand, ref]
  refine ⟨⟨fun L j => cyclicGapSymmetrizeProbability (π L j), ?_, ?_, ?_⟩⟩
  · intro L j
    exact cyclicGapSymmetrize_fst _ _ (hfst L j) (hRefInvar j)
  · intro L hL j
    have he := cyclicGapSymmetrize_snd _ _ (hsnd L j) (hCandInvar L j)
    change (cyclicGapSymmetrize (π L j).toMeasure).map Prod.snd = _
    simpa only [cand, dite_eq_left hL] using he
  · intro k ε hε
    exact tendsto_weighted_goodSector_endBlock_probability_zero_of_bregmanCouplingBound
      (fun j : ℕ => j+1) goodCyclicGapSectors w H (fun L j => (π L j).toMeasure) ref k
      hβ id (eventually_gt_atTop (0 : ℝ))
      (fun L => (sum_goodCyclicGapSectors_eq P L).trans_le prob_le_one)
      (fun _ _ hj => (mem_goodCyclicGapSectors_iff.mp hj).1)
      (fun _ _ hj => (mem_goodCyclicGapSectors_iff.mp hj).2.1)
      (fun L j _ => hfst L j) hRefInvar hRefSupp
      (fun L j _ => ae_gapPair_support (hfst L j) (hsnd L j) (hRefSupp j) (hCandSupp L j))
      hcost hH hε

theorem IsSolution.exists_cyclicGapTransportFamily {q β : ℝ} {P : PointProcess}
    (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2) (hRigid : NumberRigid P)
    (hV : LogarithmicCircularCumulativeBound β) (hB : CircularGapBregmanTransport β) :
    Nonempty (CyclicGapTransportFamily P β) := by
  have hβ := hP.2.2.1
  have hR (L : ℝ) (hL : 0 < L) : ∃ r : ℕ → Configuration,
      ∀ j, r j ∈ Configuration.fibre (box L) j := by
    obtain ⟨r,hr⟩ := exists_simple_fibre_reference (intervalWindow L hL)
    exact ⟨r,fun j => (hr j).1⟩
  have hN (L : ℝ) (hL : 0 < L) : ∃ n : Configuration → ℕ, Measurable n ∧
      ∀ᵐ γ ∂(P : Measure Configuration),
        n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L) := by
    obtain ⟨n,hn,hCount⟩ := hRigid.exists_measurable_exterior_count
      (intervalWindow L hL).measurable (intervalWindow L hL).bounded
    exact ⟨n,hn,hCount.symm⟩
  choose r hr using hR
  choose n hn hCount using hN
  apply exists_cyclicGapTransportFamily_of_gapEntropy hβ hB ?_
    (hP.tendsto_normalizedNeutralGapEntropy hq hq₂ hV r hr n hn hCount)
  intro L hL j
  exact klDiv_averagedNeutralGapLaw_lt_top_of_weighted hβ hL
    (hP.2.2.tsum_weighted_klDiv_averagedNeutralGapLaw_le hL (hr L hL) (hn L hL) (hCount L hL))
    (hP.circularConditionalEntropy_lt_top hq hq₂ hL hV (hV.linearCircularArcCountBound hβ)
      (hr L hL) (hn L hL) (hCount L hL)) j

theorem CyclicGapTransportFamily.ae_simplex_pair {P : PointProcess} {β L : ℝ}
    (T : CyclicGapTransportFamily P β) (hL : 0 < L) (j : ℕ) :
    ∀ᵐ p ∂(T.law L j).toMeasure, p.1 ∈ positiveGapSimplex (j+1) ∧
      p.2 ∈ positiveGapSimplex (j+1) := by
  have h := ae_gapPair_support (T.fst_eq L j) (T.snd_eq L hL j)
    (rootedCyclicGapLaw_ae_mem_simplex (j+1) _)
    (rootedCyclicGapLaw_ae_mem_simplex (j+1) _)
  filter_upwards [h] with p hp
  exact ⟨⟨fun i => (hp.1 i).1,hp.2.1⟩,⟨fun i => (hp.1 i).2,hp.2.2⟩⟩

end
end SineBetaDLR
end
