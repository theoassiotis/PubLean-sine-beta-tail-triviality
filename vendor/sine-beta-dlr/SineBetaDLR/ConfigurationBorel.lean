module

public import SineBetaDLR.CircularLimitUniqueness
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR.Configuration

noncomputable section

private def testBox (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)

private abbrev BoxTest (n : ℕ) :=
  {f : C(ℝ, ℝ) // Function.support f ⊆ testBox n}

private instance (n : ℕ) : Nonempty (BoxTest n) :=
  ⟨⟨0, by simp [Function.support_zero]⟩⟩

private instance (n : ℕ) : SecondCountableTopology (BoxTest n) :=
  secondCountableTopology_induced (BoxTest n) C(ℝ, ℝ) Subtype.val

private theorem boxTest_compactSupport (n : ℕ) (f : BoxTest n) :
    HasCompactSupport (f.val : ℝ → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc f.property

private def boxDense (n k : ℕ) : BoxTest n := denseSeq (BoxTest n) k

private theorem exists_boxDense_approx (n : ℕ) (f : BoxTest n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ x : ℝ, |(boxDense n k).val x - f.val x| < δ := by
  let D := testBox n
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let R : BoxTest n → C(D, ℝ) := fun g => g.val.restrict D
  have hR : Continuous R :=
    (ContinuousMap.continuous_restrict D).comp continuous_subtype_val
  have hU : IsOpen (R ⁻¹' Metric.ball (R f) δ) := Metric.isOpen_ball.preimage hR
  have hfU : f ∈ R ⁻¹' Metric.ball (R f) δ := by
    change dist (R f) (R f) < δ
    simpa using hδ
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (BoxTest n)).exists_mem_open
    hU ⟨f, hfU⟩
  refine ⟨k, fun x => ?_⟩
  by_cases hx : x ∈ D
  · have h := (ContinuousMap.dist_apply_le_dist (f := R (boxDense n k))
        (g := R f) ⟨x, hx⟩).trans_lt hk
    simpa [R, boxDense, Real.dist_eq] using h
  · have hz (g : BoxTest n) : g.val x = 0 := by
      by_contra hg
      exact hx (g.property hg)
    simp [hz, hδ]

private def boxCutoff (n : ℕ) (x : ℝ) : ℝ :=
  (thickenedIndicator (show (0 : ℝ) < 1 by norm_num) (testBox n) x : ℝ)

private theorem continuous_boxCutoff (n : ℕ) : Continuous (boxCutoff n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (show (0 : ℝ) < 1 by norm_num)
    (testBox n)).continuous

private theorem compactSupport_boxCutoff (n : ℕ) : HasCompactSupport (boxCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (testBox n)).cthickening (r := 1))
  intro x hx
  by_contra h
  apply hx
  simp only [boxCutoff, NNReal.coe_eq_zero]
  exact thickenedIndicator_zero (by norm_num) _
    (fun h' => h (Metric.thickening_subset_cthickening 1 (testBox n) h'))

private theorem boxCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ boxCutoff n x := NNReal.coe_nonneg _

private theorem boxCutoff_one (n : ℕ) {x : ℝ} (hx : x ∈ testBox n) :
    boxCutoff n x = 1 := by
  simp [boxCutoff, thickenedIndicator_one _ _ hx]

abbrev CountTestIndex := ℕ ⊕ (ℕ × ℕ)

private def countTest : CountTestIndex → VagueTest
  | .inl n => ⟨boxCutoff n, continuous_boxCutoff n, compactSupport_boxCutoff n⟩
  | .inr (n, k) => ⟨(boxDense n k).val, (boxDense n k).val.continuous,
      boxTest_compactSupport n (boxDense n k)⟩

@[no_expose] def countCoordinates (γ : Configuration) (i : CountTestIndex) : ℝ :=
  vagueCoordinates γ (countTest i)

@[instance_reducible]
private def countTopology : TopologicalSpace Configuration :=
  TopologicalSpace.induced countCoordinates inferInstance

private theorem integral_boxTest_sub_le (n : ℕ) (f g : BoxTest n) (γ : Configuration)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x, |f.val x - g.val x| ≤ δ) :
    |(∫ x, f.val x ∂γ.measure) - (∫ x, g.val x ∂γ.measure)| ≤
      δ * ∫ x, boxCutoff n x ∂γ.measure := by
  have hf := f.val.continuous.integrable_of_hasCompactSupport (boxTest_compactSupport n f)
    (μ := γ.measure)
  have hg := g.val.continuous.integrable_of_hasCompactSupport (boxTest_compactSupport n g)
    (μ := γ.measure)
  have hc := (continuous_boxCutoff n).integrable_of_hasCompactSupport
    (compactSupport_boxCutoff n) (μ := γ.measure)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  calc
    ‖∫ x, f.val x - g.val x ∂γ.measure‖ ≤ ∫ x, ‖f.val x - g.val x‖ ∂γ.measure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, δ * boxCutoff n x ∂γ.measure := by
      apply integral_mono (hf.sub hg).norm (hc.const_mul δ)
      intro x
      by_cases hx : x ∈ testBox n
      · simpa [boxCutoff_one n hx, Real.norm_eq_abs] using hfg x
      · have hz (u : BoxTest n) : u.val x = 0 := by
          by_contra hu
          exact hx (u.property hu)
        change ‖f.val x - g.val x‖ ≤ _
        rw [hz f, hz g, sub_self, norm_zero]
        exact mul_nonneg hδ (boxCutoff_nonneg n x)
    _ = δ * ∫ x, boxCutoff n x ∂γ.measure := integral_const_mul _ _

private theorem countTopology_continuous_selected (i : CountTestIndex) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => vagueCoordinates γ (countTest i)) := by
  let : TopologicalSpace Configuration := countTopology
  have hc : Continuous countCoordinates := continuous_induced_dom
  exact (continuous_apply i).comp hc

private theorem countTopology_continuous_integral_boxTest (n : ℕ) (f : BoxTest n) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => ∫ x, f.val x ∂γ.measure) := by
  let : TopologicalSpace Configuration := countTopology
  apply continuous_iff_continuousAt.mpr
  intro γ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := ∫ x, boxCutoff n x ∂γ.measure
  have hM : 0 ≤ M := integral_nonneg (boxCutoff_nonneg n)
  let δ : ℝ := ε / (3 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (M + 1) = ε / 3 := by
    dsimp [δ]
    field_simp
  obtain ⟨k, hk⟩ := exists_boxDense_approx n f hδ
  let g := boxDense n k
  have herror (η : Configuration) := integral_boxTest_sub_le n f g η hδ.le
    (fun x => (by simpa only [abs_sub_comm] using (hk x).le))
  have hc : Continuous (fun η : Configuration => ∫ x, boxCutoff n x ∂η.measure) :=
    countTopology_continuous_selected (.inl n)
  have hg : Continuous (fun η : Configuration => ∫ x, g.val x ∂η.measure) :=
    countTopology_continuous_selected (.inr (n, k))
  have hmass : ∀ᶠ η in 𝓝 γ, (∫ x, boxCutoff n x ∂η.measure) < M + 1 :=
    hc.continuousAt.eventually (Iio_mem_nhds (lt_add_one M))
  have hnear : ∀ᶠ η in 𝓝 γ,
      dist (∫ x, g.val x ∂η.measure) (∫ x, g.val x ∂γ.measure) < ε / 3 :=
    Metric.tendsto_nhds.mp hg.continuousAt (ε / 3) (by positivity)
  filter_upwards [hmass, hnear] with η hη hηg
  have hsmallη : |(∫ x, f.val x ∂η.measure) - (∫ x, g.val x ∂η.measure)| < ε / 3 :=
    (herror η).trans_lt ((mul_lt_mul_of_pos_left hη hδ).trans_eq hδeq)
  have hsmallγ : |(∫ x, f.val x ∂γ.measure) - (∫ x, g.val x ∂γ.measure)| < ε / 3 :=
    (herror γ).trans_lt ((mul_lt_mul_of_pos_left (lt_add_one M) hδ).trans_eq hδeq)
  have htri := dist_triangle (∫ x, f.val x ∂η.measure) (∫ x, g.val x ∂η.measure)
    (∫ x, f.val x ∂γ.measure)
  have htri' := dist_triangle (∫ x, g.val x ∂η.measure) (∫ x, g.val x ∂γ.measure)
    (∫ x, f.val x ∂γ.measure)
  simp only [Real.dist_eq] at hηg htri htri' ⊢
  rw [abs_sub_comm (∫ x, g.val x ∂γ.measure) (∫ x, f.val x ∂γ.measure)] at htri'
  linarith

private theorem countTopology_continuous_integral_test (f : VagueTest) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => ∫ x, f.val x ∂γ.measure) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp f.property.2.isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hs : Function.support f.val ⊆ testBox n := by
    intro x hx
    apply abs_le.mp
    have hnorm := hR x (subset_tsupport f.val hx)
    have habs : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hnorm
    exact habs.trans hn.le
  let g : BoxTest n := ⟨⟨f.val, f.property.1⟩, hs⟩
  exact countTopology_continuous_integral_boxTest n g

private theorem countTopology_eq_vagueTopology : countTopology = vagueTopology := by
  apply le_antisymm
  · apply le_iInf
    intro f
    exact (countTopology_continuous_integral_test f).le_induced
  · have hc : @Continuous Configuration (CountTestIndex → ℝ) vagueTopology inferInstance
        countCoordinates := by
      let : TopologicalSpace Configuration := vagueTopology
      apply continuous_pi
      intro i
      exact continuous_integral_test (countTest i).val
        (countTest i).property.1 (countTest i).property.2
    exact hc.le_induced

                                                                                     
theorem vagueTopology_eq_induced_countCoordinates :
    vagueTopology = TopologicalSpace.induced countCoordinates inferInstance :=
  countTopology_eq_vagueTopology.symm

/-- The vague topology of locally finite configurations is second countable. -/
instance vague_secondCountableTopology : @SecondCountableTopology Configuration vagueTopology := by
  rw [← countTopology_eq_vagueTopology]
  exact secondCountableTopology_induced Configuration (CountTestIndex → ℝ) countCoordinates

/-- Evaluation-measurable configurations carry precisely the Borel sigma-field
of their vague topology. -/
theorem measurableSpace_eq_borel_vagueTopology :
    Configuration.instMeasurableSpace = @borel Configuration vagueTopology := by
  let : TopologicalSpace Configuration := vagueTopology
  apply le_antisymm
  · rw [measurableSpace_eq_comap_vagueCoordinates]
    have hc : @Measurable Configuration (VagueTest → ℝ) (@borel Configuration vagueTopology)
        inferInstance vagueCoordinates := by
      let : MeasurableSpace Configuration := @borel Configuration vagueTopology
      apply measurable_pi_iff.mpr
      intro f
      exact (continuous_integral_test f.val f.property.1 f.property.2).borel_measurable
    exact hc.comap_le
  · rw [← countTopology_eq_vagueTopology]
    change @borel Configuration (TopologicalSpace.induced countCoordinates inferInstance) ≤ _
    rw [borel_comap, ← (BorelSpace.measurable_eq (α := CountTestIndex → ℝ))]
    have hm : Measurable countCoordinates := measurable_pi_iff.mpr fun i =>
      measurable_integral_test (countTest i).val (countTest i).property.1 (countTest i).property.2
    exact hm.comap_le

instance vague_borelSpace : @BorelSpace Configuration vagueTopology
    Configuration.instMeasurableSpace := by
  let : TopologicalSpace Configuration := vagueTopology
  exact ⟨measurableSpace_eq_borel_vagueTopology⟩

end
end SineBetaDLR.Configuration

end
