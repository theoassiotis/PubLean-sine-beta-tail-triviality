module

public import SineBetaDLR.CyclicRootTransportLaw
public import SineBetaDLR.CyclicGapLocalComparison
public import SineBetaDLR.VagueCountTightness
public import SineBetaDLR.CountMixtureConvergence
public import SineBetaDLR.CircularLimitIntensity

@[expose] public section

open Filter MeasureTheory Set Topology Fin.NatCast
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

local instance instVagueTopologyRootTransportLimit : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem forward_mem_endBlock (n k i : ℕ) [NeZero n] (hi : i ≤ k) :
    Fin.ofNat n i ∈ cyclicGapEndBlock (n := n) (k+1) := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

private theorem backward_mem_endBlock (n k i : ℕ) (hkn : k < n) [NeZero (n+1)] (hi : i ≤ k) :
    Fin.ofNat (n+1) (n-i) ∈ cyclicGapEndBlock (n := n+1) (k+1) := by
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
  have hin : i < n+1 := by omega
  have hle : (i : Fin (n+1)) ≤ -1 := by
    change ((i : Fin (n+1)) : ℕ) ≤ ((-1 : Fin (n+1)) : ℕ)
    rw [Fin.coe_neg_one, Fin.val_natCast, Nat.mod_eq_of_lt hin]
    omega
  apply Fin.ext
  rw [Fin.sub_val_of_le hle, Fin.coe_neg_one, Fin.val_natCast, Nat.mod_eq_of_lt hin,
    Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private def testDeviation (f : Configuration.VagueTest) (a : ℝ) : Set (Configuration × Configuration) :=
  {p | a < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|}

private theorem measurableSet_testDeviation (f : Configuration.VagueTest) (a : ℝ) :
    MeasurableSet (testDeviation f a) := by
  have hf := Configuration.measurable_integral_test f.val f.property.1 f.property.2
  have h : Measurable (fun p : Configuration × Configuration =>
      |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, Configuration.vagueCoordinates] using
      ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).norm
  exact measurableSet_lt measurable_const h

private theorem CyclicGapTransportFamily.rootPairSector_testDeviation_le
    {P : PointProcess} {β L : ℝ} (T : CyclicGapTransportFamily P β)
    (hβ : 0 < β) (hL : 0 < L) (j k : ℕ) (hkn : k < j)
    (f : Configuration.VagueTest) {R δ η : ℝ} (hR : 0 ≤ R)
    (hN : 2*(R+1) < ((j+1 : ℕ) : ℝ)) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hSupp : Function.support f.val ⊆ Icc (-R) R)
    (hMod : ∀ u v, |u-v| ≤ δ → |f.val u - f.val v| ≤ η) :
    (T.rootPairSector L (j+1)).toMeasure (testDeviation f ((2*(k+1) : ℕ) * η)) ≤
      (circularRootedReferenceSector hβ (j+1)).toMeasure
        {γ | k < γ.count (Icc (-(R+1)) (R+1))} +
      (T.law L j).toMeasure
        {p | ∃ i ∈ cyclicGapEndBlock (n := j+1) (k+1), δ / ((k+1 : ℕ) : ℝ) < |p.2 i - p.1 i|} := by
  let n := j+1
  let B := testDeviation f ((2*(k+1) : ℕ) * η)
  let X : Set Configuration := {γ | k < γ.count (Icc (-(R+1)) (R+1))}
  let C := (T.law L j).toMeasure
  let E : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | ∃ i ∈ cyclicGapEndBlock (n := n) (k+1), δ / ((k+1 : ℕ) : ℝ) < |p.2 i - p.1 i|}
  have hX : MeasurableSet X := measurableSet_lt measurable_const
    (Configuration.measurable_count measurableSet_Icc)
  have hRmap : C ((periodicGapRoot n ∘ Prod.fst) ⁻¹' X) =
      (circularRootedReferenceSector hβ n).toMeasure X := by
    rw [← Measure.map_apply ((measurable_periodicGapRoot n).comp measurable_fst) hX,
      ← Measure.map_map (measurable_periodicGapRoot n) measurable_fst]
    change (T.law L j).toMeasure.fst.map (periodicGapRoot n) X = _
    rw [T.fst_eq L j, periodicGapRoot_circularCyclicGapLaw_eq_reducedPalm hβ n]
    rfl
  change (C.map (gapRootsPair n)) B ≤ _
  rw [Measure.map_apply (measurable_gapRootsPair n) (measurableSet_testDeviation f _), ← hRmap]
  apply (measure_mono_ae (t := (periodicGapRoot n ∘ Prod.fst) ⁻¹' X ∪ E) ?_).trans
    (measure_union_le _ _)
  filter_upwards [T.ae_simplex_pair hL j] with p hp hDev
  by_contra hOut
  have hcount : (periodicGapRoot n p.1).count (Icc (-(R+1)) (R+1)) ≤ k :=
    le_of_not_gt (fun h => hOut (Or.inl h))
  have hgap (i : Fin n) (hi : i ∈ cyclicGapEndBlock (n := n) (k+1)) :
      |p.2 i - p.1 i| ≤ δ / ((k+1 : ℕ) : ℝ) := by
    exact le_of_not_gt (fun h => hOut (Or.inr ⟨i,hi,h⟩))
  have hCompare := periodicGapRoot_integral_comparison_of_block_coordinate_error
    p.1 p.2 hp.1 hp.2 f.val f.property.1 k hR hN hδ₀ hδ hSupp hcount
    (fun i hi => hgap _ (forward_mem_endBlock n k i hi))
    (fun i hi => hgap _ (backward_mem_endBlock j k i hkn hi)) hMod
  exact (not_lt_of_ge hCompare) hDev

private theorem CyclicGapTransportFamily.rootPairMixture_testDeviation_le
    {P : PointProcess} {β L : ℝ} (T : CyclicGapTransportFamily P β)
    (hβ : 0 < β) (hL : 0 < L) (f : Configuration.VagueTest) (k : ℕ)
    {R δ η : ℝ} (hR : 0 ≤ R) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hSupp : Function.support f.val ⊆ Icc (-R) R)
    (hMod : ∀ u v, |u-v| ≤ δ → |f.val u - f.val v| ≤ η)
    {ρ : ℝ≥0∞} (hIndices : ∀ j ∈ goodCyclicGapSectors L, k < j ∧ 2*(R+1) < ((j+1 : ℕ) : ℝ))
    (hTail : ∀ j ∈ goodCyclicGapSectors L, (circularRootedReferenceSector hβ (j+1)).toMeasure
      {γ | k < γ.count (Icc (-(R+1)) (R+1))} ≤ ρ) :
    (T.rootPairMixture L).toMeasure (testDeviation f ((2*(k+1) : ℕ) * η)) ≤
      ρ + ((∑ j ∈ goodCyclicGapSectors L, (P : Measure Configuration) (countWindowSector L (j+1)) *
        (T.law L j).toMeasure {p | ∃ i ∈ cyclicGapEndBlock (n := j+1) (k+1),
          δ / ((k+1 : ℕ) : ℝ) < |p.2 i - p.1 i|}) +
        (P : Measure Configuration) {γ | ¬ goodCountSector L γ}) := by
  let w (j : ℕ) := (P : Measure Configuration) (countWindowSector L (j+1))
  let A (j : ℕ) := (T.law L j).toMeasure {p | ∃ i ∈ cyclicGapEndBlock (n := j+1) (k+1),
    δ / ((k+1 : ℕ) : ℝ) < |p.2 i - p.1 i|}
  let D := testDeviation f ((2*(k+1) : ℕ) * η)
  let I := goodCyclicGapSectors L
  let b := (P : Measure Configuration) {γ | ¬ goodCountSector L γ}
  have hρ : (∑ j ∈ I, w j) ≤ 1 := (sum_goodCyclicGapSectors_eq P L).trans_le prob_le_one
  calc
    _ ≤ (∑ j ∈ I, w j * (T.rootPairSector L (j+1)).toMeasure D) + b :=
      T.rootPairMixture_apply_le L (measurableSet_testDeviation f _)
    _ ≤ (∑ j ∈ I, w j * (ρ + A j)) + b := by
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro j hj
      have hEntry := T.rootPairSector_testDeviation_le hβ hL j k (hIndices j hj).1 f hR
        (hIndices j hj).2 hδ₀ hδ hSupp hMod
      exact mul_le_mul' le_rfl (hEntry.trans (add_le_add (hTail j hj) le_rfl))
    _ = (∑ j ∈ I, w j) * ρ + ((∑ j ∈ I,w j * A j) + b) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_mul, add_assoc]
    _ ≤ _ := by
      exact add_le_add ((mul_le_mul' hρ (le_refl ρ)).trans_eq (one_mul ρ)) le_rfl

/-- The actual coupling has convergent compactly supported test differences.
Reference count tightness, (80), and the negligible bad sectors supply the
three error probabilities. -/
theorem CyclicGapTransportFamily.rootPairMixture_test_closeness
    {P Q : PointProcess} {β : ℝ} (T : CyclicGapTransportFamily P β)
    (hβ : 0 < β) (hV : LinearCountDiscrepancy P)
    (hReference : Tendsto (circularRootedReferenceSector hβ) atTop (𝓝 Q))
    (f : Configuration.VagueTest) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℝ => (T.rootPairMixture L).toMeasure
      {p | ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|})
        atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp f.property.2.isBounded
  let R := |r|
  have hR : 0 ≤ R := abs_nonneg _
  have hSupp : Function.support f.val ⊆ Icc (-R) R := by
    intro x hx
    have hb : |x| ≤ r := by simpa only [Real.norm_eq_abs] using hr x (subset_tsupport f.val hx)
    exact abs_le.mp (hb.trans (le_abs_self r))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_zero ha).elim
  · intro τ hτ
    obtain ⟨d,hd₀,hdτ⟩ := exists_between hτ
    have hdf : d ≠ ⊤ := ne_top_of_lt hdτ
    let e := d.toReal / 4
    have he : 0 < e := div_pos (ENNReal.toReal_pos hd₀.ne' hdf) (by norm_num)
    let ρ := ENNReal.ofReal e
    have hρ : 0 < ρ := ENNReal.ofReal_pos.mpr he
    have hρτ : ρ + ρ < τ := by
      change ENNReal.ofReal e + ENNReal.ofReal e < τ
      rw [← ENNReal.ofReal_add he.le he.le]
      have hEle : e+e ≤ d.toReal := by
        dsimp only [e]
        linarith [ENNReal.toReal_nonneg (a:=d)]
      exact ((ENNReal.ofReal_le_ofReal hEle).trans_eq (ENNReal.ofReal_toReal hdf)).trans_lt hdτ
    obtain ⟨k,hTail⟩ := eventually_count_Icc_lt_of_vagueWeakConvergence hReference (R+1) hρ
    obtain ⟨N,hTailN⟩ := eventually_atTop.mp hTail
    let A := ((2*(k+1) : ℕ) : ℝ)
    have hA : 0 < A := by positivity
    let η := ε / A
    have hη : 0 < η := div_pos hε hA
    have hεeq : A * η = ε := mul_div_cancel₀ ε hA.ne'
    obtain ⟨z,hz,hU⟩ := Metric.uniformContinuous_iff_le.mp
      (f.property.2.uniformContinuous_of_continuous f.property.1) η hη
    let δ := min z (1/2 : ℝ)
    have hδ₀ : 0 < δ := lt_min hz (by norm_num)
    have hδ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hMod (x y : ℝ) (hxy : |x-y| ≤ δ) : |f.val x-f.val y| ≤ η := by
      simpa only [Real.dist_eq] using hU (a := x) (b := y)
        (by simpa only [Real.dist_eq] using hxy.trans (min_le_left _ _))
    have hBlock := T.block_tendsto (k+1) (div_pos hδ₀ (by positivity : (0:ℝ)<(k+1 : ℕ)))
    have hSmall := hBlock.add (measure_not_goodCountSector_tendsto_zero hV)
    rw [zero_add] at hSmall
    let M := 2*((k : ℝ) + (N : ℝ) + 2*(R+1) + 3)
    have hMN : 0 < M := by dsimp only [M]; positivity
    filter_upwards [eventually_gt_atTop M, hSmall.eventually (Iio_mem_nhds hρ)] with L hLlarge hSmallL
    have hL : 0 < L := hMN.trans hLlarge
    have hRange (j : ℕ) (hj : j ∈ goodCyclicGapSectors L) :
        k < j ∧ 2*(R+1) < ((j+1 : ℕ) : ℝ) ∧ N ≤ j+1 := by
      have ht := (mem_goodCyclicGapSectors_iff.mp hj).2.1
      dsimp only [M] at hLlarge
      push_cast at ht
      refine ⟨?_,?_,?_⟩
      · exact_mod_cast (show (k:ℝ)<(j:ℝ) by linarith [hR, Nat.cast_nonneg (α:=ℝ) N])
      · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) N]
      · exact_mod_cast (show (N:ℝ)≤((j+1 : ℕ):ℝ) by push_cast; linarith [hR,Nat.cast_nonneg (α:=ℝ) k])
    have hBound := T.rootPairMixture_testDeviation_le hβ hL f k hR hδ₀.le hδ hSupp hMod
      (fun j hj => ⟨(hRange j hj).1,(hRange j hj).2.1⟩)
      (fun j hj => (hTailN (j+1) (hRange j hj).2.2).le)
    rw [show ((2*(k+1) : ℕ) : ℝ) * η = ε from hεeq] at hBound
    exact (hBound.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hSmallL)).trans hρτ

theorem circularRootedReferenceSector_tendsto {β : ℝ} (hβ : 0 < β) {S : PointProcess}
    (hS : IsSineBeta β S) (hV : LinearCircularArcCountBound β) :
    Tendsto (circularRootedReferenceSector hβ) atTop
      (𝓝 (reducedPalm S (hS.unitIntensity_of_linearCircularArcCountBound hβ hV))) :=
  (tendsto_add_atTop_iff_nat 1).mp (hS.tendsto_periodicCircular_reducedPalm_of_arcVariance hβ hV)

/-- Proposition 8.4. The actual cyclic candidate law converges to the weak
limit of the circular reduced Palm laws. This keeps the finite bad sectors
in the coupling and uses their vanishing total probability. -/
theorem CyclicGapTransportFamily.tendsto_cyclicRootedCandidateLaw
    {ι : Type*} {l : Filter ι} {P Q : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (hβ : 0 < β) (hV : LinearCountDiscrepancy P)
    (hRef : Tendsto (circularRootedReferenceSector hβ) atTop (𝓝 Q))
    {L : ι → ℝ} (hL : ∀ i, 0 < L i) (hLength : Tendsto L l atTop) :
    Tendsto (β := PointProcess) (fun i => (⟨cyclicRootedCandidateLaw P β (hL i),
      cyclicRootedCandidateLaw_probability P hβ (hL i)⟩ : PointProcess)) l (𝓝 Q) := by
  have hMix := tendsto_countSectorMixtureProbability hV hRef
  have hFst : Tendsto (β := PointProcess) (fun L : ℝ => (T.rootPairMixture L).map Prod.fst) atTop (𝓝 Q) := by
    apply hMix.congr
    intro L
    exact Subtype.ext (T.rootPairMixture_fst hβ L).symm
  have hSnd := tendsto_vague_snd_of_fst_of_test_closeness T.rootPairMixture Q hFst
    (fun f ε hε => T.rootPairMixture_test_closeness hβ hV hRef f hε)
  apply (hSnd.comp hLength).congr
  intro i
  exact Subtype.ext (T.rootPairMixture_snd (hL i))

end
end SineBetaDLR
end
