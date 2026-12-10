module

public import SineBetaDLR.ExteriorCountEntropy
public import SineBetaDLR.SectorGapEntropy

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Function ProbabilityTheory

namespace SineBetaDLR

noncomputable section

private theorem CanonicalDLR.ae_exteriorCountGibbs_ac_circularReplacement
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    ∀ᵐ d ∂exteriorCountMarginal P (intervalWindow L hL),
      exteriorCountGibbsKernel β (intervalWindow L hL) r d ≪ exteriorCountCircularKernel β hL d := by
  let Λ := intervalWindow L hL
  filter_upwards [hD.ae_mem_exteriorCountUniformSet Λ (isCompact_box L) hr] with d hd
  let n : Configuration → ℕ := fun _ => d.2
  obtain ⟨_, hGibbs⟩ := exteriorGibbsMeasure_eq_tilted hD.1 Λ (isCompact_box L) r
    (n := n) measurable_const d.1 (hr _) hd
  change exteriorGibbsMeasure β Λ r n d.1 ≪ circularReplacement β L hL d.2
  rw [hGibbs]
  exact (tilted_absolutelyContinuous _ _).trans
    (circularReplacement_mutuallyAbsolutelyContinuous hD.1 hL d.2).2

private theorem exteriorCountMarginal_sector_eq (P : PointProcess) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    exteriorCountMarginal P (intervalWindow L hL) {d | d.2 = j} =
      (P : Measure Configuration) (countWindowSector L j) :=
  Measure.map_apply (measurable_exteriorCountDatum (intervalWindow L hL))
    (measurableSet_eq_fun measurable_snd measurable_const)

private theorem CanonicalDLR.exteriorCountSectorGibbsAverage_eq {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) (j : ℕ) :
    (((exteriorCountMarginal P (intervalWindow L hL))[|{d | d.2 = j}]) ⊗ₘ
      exteriorCountGibbsKernel β (intervalWindow L hL) r).snd =
      ((P : Measure Configuration)[|countWindowSector L j]).map
        (fun γ => γ.restrict (box L) (measurableSet_box L)) := by
  let Λ := intervalWindow L hL
  let α := exteriorCountMarginal P Λ
  let K := exteriorCountGibbsKernel β Λ r
  let E : Set ExteriorCount := {d | d.2 = j}
  let Z := fun γ : Configuration => (exteriorCountDatum Λ γ, γ.restrict Λ.carrier Λ.measurable)
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd measurable_const
  have hZ : Measurable Z := measurable_exteriorCountInterior Λ
  have hProj : Z ⁻¹' (Prod.fst ⁻¹' E) = countWindowSector L j := rfl
  have hMass : α E = (P : Measure Configuration) (countWindowSector L j) :=
    exteriorCountMarginal_sector_eq P hL j
  have hJ : (P : Measure Configuration).map Z = α ⊗ₘ K :=
    hD.exteriorCountInteriorLaw_eq_compProd Λ hr
  change ((α[|E]) ⊗ₘ K).map Prod.snd =
    ((P : Measure Configuration)[|countWindowSector L j]).map (Prod.snd ∘ Z)
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.compProd_smul_left,
    compProd_restrict_fst α K hE, ← hJ, Measure.restrict_map hZ (measurable_fst hE),
    hProj, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ (measurable_snd.comp hZ).aemeasurable,
    Measure.map_map measurable_snd hZ, hMass]

private theorem CanonicalDLR.averagedNeutralSectorLaw_eq_exteriorCountAverage {β L : ℝ}
    {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    (j : ℕ) (hMass : (P : Measure Configuration) (countWindowSector L j) ≠ 0) :
    averagedNeutralSectorLaw P β hL j =
      ((((exteriorCountMarginal P (intervalWindow L hL))[|{d | d.2 = j}]) ⊗ₘ
        exteriorCountGibbsKernel β (intervalWindow L hL) r).snd).map
          (neutralSectorDilation L hL j) := by
  rw [hD.exteriorCountSectorGibbsAverage_eq hL hr j, averagedNeutralSectorLaw, ite_eq_right hMass,
    Measure.map_map (measurable_neutralSectorDilation hL j)
      (Configuration.measurable_restrict (measurableSet_box L))]
  apply Measure.map_congr
  filter_upwards [ae_cond_mem (measurableSet_countWindowSector L j) (μ := (P : Measure Configuration))]
    with γ hγ
  change γ.count (box L) = j at hγ
  simp only [candidateNeutralConfiguration, Function.comp_apply, neutralSectorDilation, hγ]

private theorem CanonicalDLR.exteriorCount_weighted_klDiv_sector_le {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) (j : ℕ) :
    (P : Measure Configuration) (countWindowSector L j) *
      klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) ≤
      ∫⁻ d in {d | d.2 = j}, klDiv (exteriorCountGibbsKernel β (intervalWindow L hL) r d)
        (exteriorCountCircularKernel β hL d) ∂exteriorCountMarginal P (intervalWindow L hL) := by
  let p := (P : Measure Configuration) (countWindowSector L j)
  by_cases hp : p = 0
  · change p * _ ≤ _
    rw [hp, zero_mul]
    exact zero_le
  let α := exteriorCountMarginal P (intervalWindow L hL)
  let E : Set ExteriorCount := {d | d.2 = j}
  let K := exteriorCountGibbsKernel β (intervalWindow L hL) r
  let R := circularReplacement β L hL j
  let μ := α[|E]
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd measurable_const
  have hMass : α E = p := exteriorCountMarginal_sector_eq P hL j
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure (by simpa only [hMass] using hp)
  have : IsProbabilityMeasure R := circularReplacement_probability hD.1 hL j
  have hAC : ∀ᵐ d ∂μ, K d ≪ R := by
    filter_upwards [ae_cond_mem hE (μ := α),
      (cond_absolutelyContinuous (μ := α) (s := E)).ae_le
        (hD.ae_exteriorCountGibbs_ac_circularReplacement hL hr)] with d hd ha
    change d.2 = j at hd
    change K d ≪ circularReplacement β L hL d.2 at ha
    simpa only [R, hd] using ha
  have hBound : klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) ≤
      ∫⁻ d, klDiv (K d) R ∂μ := by
    rw [hD.averagedNeutralSectorLaw_eq_exteriorCountAverage hL hr j hp,
      ← circularReplacement_map_neutralSectorDilation hL j]
    exact (klDiv_map_le _ _ (measurable_neutralSectorDilation hL j)).trans
      (klDiv_average_kernel_le μ K R hAC)
  change p * _ ≤ ∫⁻ d in E, _ ∂α
  refine (mul_le_mul' (le_refl p) hBound).trans_eq ?_
  have hInt : (∫⁻ d, klDiv (K d) R ∂μ) =
      ∫⁻ d, klDiv (K d) (exteriorCountCircularKernel β hL d) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_cond_mem hE (μ := α)] with d hd
    change d.2 = j at hd
    change klDiv (K d) R = klDiv (K d) (circularReplacement β L hL d.2)
    rw [hd]
  rw [hInt]
  dsimp only [μ, ProbabilityTheory.cond]
  rw [lintegral_smul_measure, smul_eq_mul, hMass, ← mul_assoc,
    ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_mul]

/-- The KL contraction (64) with a common exterior-and-count datum. -/
theorem CanonicalDLR.tsum_weighted_klDiv_sector_le_exteriorCountEntropy
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j) *
      klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j)) ≤
      exteriorCountConditionalEntropy P β hL r := by
  let E := fun j : ℕ => {d : ExteriorCount | d.2 = j}
  let f := fun d => klDiv (exteriorCountGibbsKernel β (intervalWindow L hL) r d)
    (exteriorCountCircularKernel β hL d)
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_eq_fun measurable_snd measurable_const
  have hUnion : (⋃ j : ℕ, E j) = univ := by
    ext d
    simp [E]
  have hDis : Pairwise (Disjoint on E) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro d ha hb
    exact hab (ha.symm.trans hb)
  calc
    _ ≤ ∑' j, ∫⁻ d in E j, f d ∂exteriorCountMarginal P (intervalWindow L hL) :=
      ENNReal.tsum_le_tsum fun j => hD.exteriorCount_weighted_klDiv_sector_le hL hr j
    _ = _ := by
      rw [← lintegral_iUnion hE hDis, hUnion, Measure.restrict_univ]
      rfl

/-- The count weights and actual gap laws in (66) are unchanged. -/
theorem CanonicalDLR.tsum_weighted_klDiv_gap_le_exteriorCountEntropy
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
      klDiv (averagedNeutralGapLaw P β hL (j+1)) (circularCyclicGapLaw β (j+1))) ≤
      exteriorCountConditionalEntropy P β hL r := by
  calc
    _ ≤ ∑' j : ℕ, (P : Measure Configuration) (countWindowSector L (j+1)) *
        klDiv (averagedNeutralSectorLaw P β hL (j+1)) (periodicGibbsConfigurationLaw β (j+1)) :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (klDiv_averagedNeutralGapLaw_le P hD.1 hL (j+1))
    _ ≤ ∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j) *
        klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) :=
      ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => j+1) Nat.succ_injective
        (fun j => (P : Measure Configuration) (countWindowSector L j) *
          klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j))
    _ ≤ _ := hD.tsum_weighted_klDiv_sector_le_exteriorCountEntropy hL hr

end

end SineBetaDLR

end
