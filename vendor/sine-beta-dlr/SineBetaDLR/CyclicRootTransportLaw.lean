module

public import SineBetaDLR.SectorGapEntropy
public import SineBetaDLR.CyclicRootedCandidateLaw

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- Both periodized reduced roots of a sector gap coupling. -/
def gapRootsPair (n : ℕ) [NeZero n] (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Configuration × Configuration := (periodicGapRoot n p.1,periodicGapRoot n p.2)

theorem measurable_gapRootsPair (n : ℕ) [NeZero n] : Measurable (gapRootsPair n) :=
  ((measurable_periodicGapRoot n).comp measurable_fst).prodMk
    ((measurable_periodicGapRoot n).comp measurable_snd)

/-- The reference law for a rooted count sector. The vacuum convention for
the zero-sector reference has vanishing weight in the limit. -/
def circularRootedReferenceSector {β : ℝ} (hβ : 0 < β) : ℕ → PointProcess
  | 0 => ⟨Measure.dirac Configuration.empty,inferInstance⟩
  | j+1 => reducedPalm (periodicCircularProcess β hβ (j+1) (Nat.succ_pos j))
      (periodicCircularProcess_unitIntensity β hβ (j+1) (Nat.succ_pos j))

/-- The sector law of the two roots. Bad sectors are left in the mixture,
and their total mass is estimated separately. -/
def CyclicGapTransportFamily.rootPairSector {P : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (L : ℝ) : ℕ → ProbabilityMeasure (Configuration × Configuration)
  | 0 => ⟨Measure.dirac (Configuration.empty,Configuration.empty),inferInstance⟩
  | j+1 => (T.law L j).map (gapRootsPair (j+1))

theorem CyclicGapTransportFamily.rootPairSector_fst {P : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (hβ : 0 < β) (L : ℝ) (n : ℕ) :
    (T.rootPairSector L n).toMeasure.map Prod.fst = (circularRootedReferenceSector hβ n).toMeasure := by
  cases n with
  | zero =>
    change (Measure.dirac (Configuration.empty,Configuration.empty)).map Prod.fst = _
    rw [Measure.map_dirac' measurable_fst]
    rfl
  | succ j =>
    change ((T.law L j).toMeasure.map (gapRootsPair (j+1))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (measurable_gapRootsPair (j+1))]
    change (T.law L j).toMeasure.map (periodicGapRoot (j+1) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_periodicGapRoot (j+1)) measurable_fst]
    change (T.law L j).toMeasure.fst.map (periodicGapRoot (j+1)) = _
    rw [T.fst_eq L j]
    exact periodicGapRoot_circularCyclicGapLaw_eq_reducedPalm hβ (j+1)

theorem CyclicGapTransportFamily.rootPairSector_snd {P : PointProcess} {β L : ℝ}
    (T : CyclicGapTransportFamily P β) (hL : 0 < L) (n : ℕ) :
    (T.rootPairSector L n).toMeasure.map Prod.snd = cyclicRootedCandidateSector P β hL n := by
  cases n with
  | zero =>
    change (Measure.dirac (Configuration.empty,Configuration.empty)).map Prod.snd = _
    rw [Measure.map_dirac' measurable_snd]
    simp [cyclicRootedCandidateSector]
  | succ j =>
    change ((T.law L j).toMeasure.map (gapRootsPair (j+1))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_gapRootsPair (j+1))]
    change (T.law L j).toMeasure.map (periodicGapRoot (j+1) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_periodicGapRoot (j+1)) measurable_snd]
    change (T.law L j).toMeasure.snd.map (periodicGapRoot (j+1)) = _
    rw [T.snd_eq L hL j]
    simp only [cyclicRootedCandidateSector, dite_eq_left (Nat.succ_pos j), averagedNeutralGapLaw]

/-- Full probability coupling of the rooted reference and candidate laws. -/
def CyclicGapTransportFamily.rootPairMixture {P : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (L : ℝ) : ProbabilityMeasure (Configuration × Configuration) := by
  refine ⟨Measure.sum (fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
    (T.rootPairSector L n).toMeasure),⟨?_⟩⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_countWindowSector P L

theorem CyclicGapTransportFamily.rootPairMixture_fst {P : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (hβ : 0 < β) (L : ℝ) :
    ((T.rootPairMixture L).map Prod.fst).toMeasure =
      Measure.sum (fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
        (circularRootedReferenceSector hβ n).toMeasure) := by
  change (Measure.sum _).map Prod.fst = _
  rw [Measure.map_sum measurable_fst.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_fst.aemeasurable, T.rootPairSector_fst hβ L n]

theorem CyclicGapTransportFamily.rootPairMixture_snd {P : PointProcess} {β L : ℝ}
    (T : CyclicGapTransportFamily P β) (hL : 0 < L) :
    ((T.rootPairMixture L).map Prod.snd).toMeasure = cyclicRootedCandidateLaw P β hL := by
  change (Measure.sum _).map Prod.snd = _
  rw [cyclicRootedCandidateLaw, Measure.map_sum measurable_snd.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_snd.aemeasurable, T.rootPairSector_snd hL n]

/-- The bad sectors contribute at most their mass to an event under the
full rooted coupling. The remaining sum uses the exact good sector range. -/
theorem CyclicGapTransportFamily.rootPairMixture_apply_le {P : PointProcess} {β : ℝ}
    (T : CyclicGapTransportFamily P β) (L : ℝ) {B : Set (Configuration × Configuration)}
    (hB : MeasurableSet B) : (T.rootPairMixture L).toMeasure B ≤
      (∑ j ∈ goodCyclicGapSectors L, (P : Measure Configuration) (countWindowSector L (j+1)) *
        (T.rootPairSector L (j+1)).toMeasure B) +
        (P : Measure Configuration) {γ | ¬ goodCountSector L γ} := by
  let e : ℕ ↪ ℕ := ⟨fun j => j+1,Nat.succ_injective⟩
  let J := (goodCyclicGapSectors L).map e
  let w (n : ℕ) := (P : Measure Configuration) (countWindowSector L n)
  let a (n : ℕ) := if n ∈ J then w n * (T.rootPairSector L n).toMeasure B else 0
  let b (n : ℕ) := w n * (if n ∈ J then 0 else 1)
  have hJ (γ : Configuration) : γ.count (box L) ∈ J ↔ goodCountSector L γ := by
    rw [← show γ ∈ {γ : Configuration | goodCountSector L γ} ↔ goodCountSector L γ from Iff.rfl,
      ← biUnion_goodCyclicGapSectors L, mem_iUnion₂]
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
      exact ⟨j,hj,he.symm⟩
    · rintro ⟨j,hj,he⟩
      exact Finset.mem_map.mpr ⟨j,hj,he.symm⟩
  have hA : (∑' n, a n) = ∑ j ∈ goodCyclicGapSectors L, w (j+1) *
      (T.rootPairSector L (j+1)).toMeasure B := by
    rw [tsum_eq_sum (s := J) (fun n hn => ite_eq_right hn)]
    calc
      _ = ∑ n ∈ J, w n * (T.rootPairSector L n).toMeasure B :=
        Finset.sum_congr rfl fun n hn => ite_eq_left hn
      _ = _ := Finset.sum_map (goodCyclicGapSectors L) e _
  have hBad : (∑' n, b n) = (P : Measure Configuration) {γ | ¬ goodCountSector L γ} := by
    rw [show (∑' n, b n) = ∑' n, w n * (if n ∈ J then 0 else 1) from rfl,
      tsum_countWindowSector_mul]
    have hInt (γ : Configuration) : (if γ.count (box L) ∈ J then 0 else 1 : ℝ≥0∞) =
        {γ | ¬ goodCountSector L γ}.indicator 1 γ := by
      by_cases hh : goodCountSector L γ
      · have hC := (hJ γ).mpr hh
        simp [Set.indicator, hh, hC]
      · have hC : γ.count (box L) ∉ J := fun h => hh ((hJ γ).mp h)
        simp [Set.indicator, hh, hC]
    simp_rw [hInt]
    exact lintegral_indicator_one (measurableSet_goodCountSector L).compl
  change (Measure.sum _ : Measure (Configuration × Configuration)) B ≤ _
  rw [Measure.sum_apply _ hB, ← hA, ← hBad, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  change w n * (T.rootPairSector L n).toMeasure B ≤ a n + b n
  by_cases hn : n ∈ J
  · simp only [a,b,ite_eq_left hn,mul_zero,add_zero,le_refl]
  · simp only [a,b,ite_eq_right hn,mul_one,zero_add]
    simpa only [mul_one] using mul_le_mul' (le_refl (w n)) (prob_le_one (μ := (T.rootPairSector L n).toMeasure))

end
end SineBetaDLR
end
