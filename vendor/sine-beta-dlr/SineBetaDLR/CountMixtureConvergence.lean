module

public import SineBetaDLR.FixedSectorAveraging
public import SineBetaDLR.CountConcentration
public import SineBetaDLR.MarkedConfigurationBorel
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SineBetaDLR
noncomputable section

local instance instVagueTopologyCountMixture : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Mix a family of configuration probabilities using the actual window-count
sector probabilities. The zero-count reference is unrestricted. -/
def countSectorMixture (P : PointProcess) (L : ℝ) (Q : ℕ → PointProcess) :
    Measure Configuration :=
  Measure.sum (fun n : ℕ => (P : Measure Configuration) (countWindowSector L n) •
    (Q n : Measure Configuration))

instance countSectorMixture_isProbabilityMeasure (P : PointProcess) (L : ℝ)
    (Q : ℕ → PointProcess) : IsProbabilityMeasure (countSectorMixture P L Q) := by
  constructor
  rw [countSectorMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_countWindowSector P L

/-- Probability-law version of the count-sector mixture. -/
def countSectorMixtureProbability (P : PointProcess) (L : ℝ) (Q : ℕ → PointProcess) :
    PointProcess := ⟨countSectorMixture P L Q, inferInstance⟩

/-- Evaluating the mixture is averaging the selected reference law over the
original process's actual count. -/
theorem countSectorMixture_apply (P : PointProcess) (L : ℝ) (Q : ℕ → PointProcess)
    {A : Set Configuration} (hA : MeasurableSet A) :
    countSectorMixture P L Q A =
      ∫⁻ γ, (Q (γ.count (box L)) : Measure Configuration) A ∂(P : Measure Configuration) := by
  rw [countSectorMixture, Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact tsum_countWindowSector_mul P L (fun n => (Q n : Measure Configuration) A)

/-- The original good-sector probability tends to one. -/
theorem measure_goodCountSector_tendsto_one {P : PointProcess}
    (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (P : Measure Configuration) {γ | goodCountSector L γ}) atTop (𝓝 1) := by
  have he (L : ℝ) : (P : Measure Configuration) {γ | goodCountSector L γ} =
      1 - (P : Measure Configuration) {γ | ¬ goodCountSector L γ} := by
    simpa only [compl_ofPred, not_not, measure_univ] using
      (measure_compl (μ := (P : Measure Configuration))
        (measurableSet_goodCountSector L).compl (measure_ne_top _ _))
  simp_rw [he]
  have ht := ENNReal.tendsto_sub (a := (1 : ℝ≥0∞)) (b := 0) (Or.inl (by norm_num))
  simpa only [Function.comp_def, tsub_zero] using ht.comp
    (tendsto_const_nhds.prodMk_nhds (measure_not_goodCountSector_tendsto_zero hV))

/-- An eventually valid uniform lower bound on the large-count references
passes to the mixture, multiplied by the good-sector mass. -/
theorem eventually_goodSector_mul_le_countSectorMixture
    (P : PointProcess) (Q : ℕ → PointProcess) {A : Set Configuration}
    (hA : MeasurableSet A) {a : ℝ≥0∞}
    (ha : ∀ᶠ n : ℕ in atTop, a ≤ (Q n : Measure Configuration) A) :
    ∀ᶠ L : ℝ in atTop,
      a * (P : Measure Configuration) {γ | goodCountSector L γ} ≤ countSectorMixture P L Q A := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_ge_atTop (2 * (N : ℝ))] with L hL
  rw [countSectorMixture_apply P L Q hA]
  calc
    _ = ∫⁻ γ, a * {γ | goodCountSector L γ}.indicator (fun _ => (1 : ℝ≥0∞)) γ
        ∂(P : Measure Configuration) := by
      rw [lintegral_const_mul a (measurable_const.indicator (measurableSet_goodCountSector L)),
        lintegral_indicator (measurableSet_goodCountSector L)]
      simp
    _ ≤ _ := by
      apply lintegral_mono
      intro γ
      dsimp only
      by_cases hγ : goodCountSector L γ
      · have hmem : γ ∈ {γ | goodCountSector L γ} := hγ
        rw [indicator_of_mem hmem, mul_one]
        apply hN (γ.count (box L))
        have hnR : (N : ℝ) ≤ (γ.count (box L) : ℝ) := by
          have hg := hγ.2.1
          linarith
        exact_mod_cast hnR
      · have hmem : γ ∉ {γ | goodCountSector L γ} := hγ
        rw [indicator_of_notMem hmem, mul_zero]
        exact bot_le

/-- Weak vague convergence of the count-sector mixture to the limiting
reference law. Count concentration forces the sampled sector to infinity, so
no assumption on the zero sector or any fixed small sector is needed. -/
theorem tendsto_countSectorMixtureProbability {P : PointProcess}
    (hV : LinearCountDiscrepancy P) {Q : ℕ → PointProcess} {Qlim : PointProcess}
    (hQ : Tendsto Q atTop (𝓝 Qlim)) :
    Tendsto (fun L : ℝ => countSectorMixtureProbability P L Q) atTop (𝓝 Qlim) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro A hA
  apply (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).mpr
  intro r hr
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  have hs' : (s : ℝ≥0∞) < (Qlim : Measure Configuration) A := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top (Qlim : Measure Configuration) A)]
    exact ENNReal.coe_lt_coe.mpr hs
  have hlarge : ∀ᶠ n : ℕ in atTop, (s : ℝ≥0∞) ≤ (Q n : Measure Configuration) A := by
    have he := eventually_lt_of_lt_liminf (hs'.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hA))
    exact he.mono (fun n hn => hn.le)
  have hmass : Tendsto (fun L : ℝ => (s : ℝ≥0∞) *
      (P : Measure Configuration) {γ | goodCountSector L γ}) atTop (𝓝 (s : ℝ≥0∞)) := by
    simpa only [mul_one] using ENNReal.Tendsto.const_mul
      (measure_goodCountSector_tendsto_one hV) (Or.inr ENNReal.coe_ne_top)
  have hsmall : ∀ᶠ L : ℝ in atTop, (r : ℝ≥0∞) < (s : ℝ≥0∞) *
      (P : Measure Configuration) {γ | goodCountSector L γ} :=
    hmass.eventually (lt_mem_nhds (ENNReal.coe_lt_coe.mpr hrs))
  filter_upwards [hsmall, eventually_goodSector_mul_le_countSectorMixture P Q hA.measurableSet hlarge]
    with L hL hbound
  have he : (r : ℝ≥0∞) < countSectorMixture P L Q A := hL.trans_le hbound
  apply ENNReal.coe_lt_coe.mp
  change (r : ℝ≥0∞) < ((countSectorMixture P L Q A).toNNReal : ℝ≥0∞)
  rwa [ENNReal.coe_toNNReal (measure_ne_top (countSectorMixture P L Q) A)]

end
end SineBetaDLR
end
