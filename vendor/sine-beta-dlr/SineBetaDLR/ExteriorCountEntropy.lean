module

public import SineBetaDLR.ExteriorCountBoundary

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- Relative entropy of the two kernels over the common exterior-and-count law. -/
def exteriorCountConditionalEntropy (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) : ℝ≥0∞ :=
  ∫⁻ d, klDiv (exteriorCountGibbsKernel β (intervalWindow L hL) r d)
    (exteriorCountCircularKernel β hL d) ∂exteriorCountMarginal P (intervalWindow L hL)

private def exteriorCountEntropyEnvelope (β L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (p : ExteriorCount × Configuration × Configuration) : ℝ≥0∞ :=
  circularEntropyEnvelope β L hL r (fun _ => p.1.2) (exteriorCountForget p)

private theorem CanonicalDLR.exteriorCountConditionalEntropy_le_envelope
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    exteriorCountConditionalEntropy P β hL r ≤
      ∫⁻ p, exteriorCountEntropyEnvelope β L hL r p ∂exteriorCountReplacementTriple P β hL r := by
  let Λ := intervalWindow L hL
  let K := exteriorCountGibbsKernel β Λ r
  let R := exteriorCountCircularKernel β hL
  let : IsMarkovKernel R := exteriorCountCircularKernel_markov hP.1 hL
  have hB : Measurable (exteriorCountEntropyEnvelope β L hL r) :=
    measurable_exteriorCount_fixed (F := fun j => circularEntropyEnvelope β L hL r (fun _ => j))
      (fun _ => measurable_circularEntropyEnvelope β L hL r measurable_const)
  unfold exteriorCountConditionalEntropy exteriorCountReplacementTriple
  rw [Measure.lintegral_compProd hB]
  apply lintegral_mono_ae
  filter_upwards [hP.ae_mem_exteriorCountUniformSet Λ (isCompact_box L) hr] with d hd
  change klDiv (K d) (R d) ≤ ∫⁻ p, exteriorCountEntropyEnvelope β L hL r (d, p) ∂(K ×ₖ R) d
  rw [Kernel.prod_apply]
  let n : Configuration → ℕ := fun _ => d.2
  change klDiv (exteriorGibbsMeasure β Λ r n d.1) (circularReplacement β L hL d.2) ≤
    ∫⁻ p, circularEntropyEnvelope β L hL r n (d.1, p)
      ∂(exteriorGibbsMeasure β Λ r n d.1).prod (circularReplacement β L hL d.2)
  rw [lintegral_circularEntropyEnvelope_sector hP.1 hL r (n := n) measurable_const d.1]
  exact klDiv_exteriorGibbs_le_four_terms hP.1 hL r (n := n) measurable_const d.1 (hr _) hd

private theorem measurable_marked_observable {α : Type*} [MeasurableSpace α]
    {f : ℕ → Configuration → α} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun p : ExteriorCount × Configuration => f p.1.2 p.2) :=
  (measurable_from_prod_countable_right (f := fun p => f p.1 p.2) hf).comp
    (measurable_fst.snd.prodMk measurable_snd)

private theorem lintegral_exteriorCountEntropyEnvelope (β L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) (μ : Measure (ExteriorCount × Configuration × Configuration)) :
    (∫⁻ p, exteriorCountEntropyEnvelope β L hL r p ∂μ) =
      ENNReal.ofReal (β / 2) *
          (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL p.1.2 p.2.1| ∂μ) +
        ENNReal.ofReal (β / 2) *
          (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL p.1.2 p.2.2| ∂μ) +
        ENNReal.ofReal β *
          (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL p.1.2 p.2.1| ∂μ) +
        ENNReal.ofReal β * (∫⁻ p, ENNReal.ofReal |exteriorCountBoundaryPotential L hL r p| ∂μ) := by
  let E := fun (n : ℕ) η => ENNReal.ofReal |neutralFibrePeriodicError L hL n η|
  let W := fun (n : ℕ) η => ENNReal.ofReal |neutralFibreWeightedStatistic L hL n η|
  let B := fun p => ENNReal.ofReal |exteriorCountBoundaryPotential L hL r p|
  let b := ENNReal.ofReal (β / 2)
  let c := ENNReal.ofReal β
  have hE n : Measurable (E n) := by
    simpa only [E, Real.norm_eq_abs] using (measurable_neutralFibrePeriodicError hL n).norm.ennreal_ofReal
  have hW n : Measurable (W n) := by
    simpa only [W, Real.norm_eq_abs] using (measurable_neutralFibreWeightedStatistic hL n).norm.ennreal_ofReal
  have h₁ : Measurable (fun p : ExteriorCount × Configuration × Configuration => E p.1.2 p.2.1) :=
    (measurable_marked_observable hE).comp (measurable_fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun p : ExteriorCount × Configuration × Configuration => E p.1.2 p.2.2) :=
    (measurable_marked_observable hE).comp (measurable_fst.prodMk measurable_snd.snd)
  have h₃ : Measurable (fun p : ExteriorCount × Configuration × Configuration => W p.1.2 p.2.1) :=
    (measurable_marked_observable hW).comp (measurable_fst.prodMk measurable_snd.fst)
  have h₄ : Measurable B := by
    simpa only [B, Real.norm_eq_abs] using
      (measurable_exteriorCountBoundaryPotential L hL r).norm.ennreal_ofReal
  change (∫⁻ p : ExteriorCount × Configuration × Configuration,
    b * E p.1.2 p.2.1 + b * E p.1.2 p.2.2 + c * W p.1.2 p.2.1 + c * B p ∂μ) = _
  have hA₁ := lintegral_add_left (μ := μ) (h₁.const_mul b) (fun p => b * E p.1.2 p.2.2)
  have hA₂ := lintegral_add_left (μ := μ) ((h₁.const_mul b).add (h₂.const_mul b))
    (fun p => c * W p.1.2 p.2.1)
  have hA₃ := lintegral_add_left (μ := μ) (((h₁.const_mul b).add (h₂.const_mul b)).add (h₃.const_mul c))
    (fun p => c * B p)
  simp only [Pi.add_apply] at hA₂ hA₃
  rw [hA₃, hA₂, hA₁, lintegral_const_mul _ h₁, lintegral_const_mul _ h₂,
    lintegral_const_mul _ h₃, lintegral_const_mul _ h₄]

private theorem CanonicalDLR.exteriorCountReplacement_left_lintegral
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    (f : ℕ → Configuration → ℝ≥0∞) (hf : ∀ N, Measurable (f N)) :
    (∫⁻ p, f p.1.2 p.2.1 ∂exteriorCountReplacementTriple P β hL r) =
      ∫⁻ γ, f (γ.count (box L)) (γ.restrict (box L) (measurableSet_box L)) ∂(P : Measure Configuration) := by
  let Λ := intervalWindow L hL
  let R := circularReplacementKernel β hL (fun γ => γ.count (box L))
    (Configuration.measurable_count (measurableSet_box L))
  let : IsMarkovKernel R := circularReplacementKernel_markov hD.1 hL _ _
  let F := fun p : ExteriorCount × Configuration × Configuration => f p.1.2 p.2.1
  have hF : Measurable F := (measurable_marked_observable hf).comp
    (measurable_fst.prodMk measurable_snd.fst)
  rw [← hD.circularReplacementJoint_map_exteriorCount hL hr]
  change (∫⁻ p, F p ∂((P : Measure Configuration) ⊗ₘ R).map (exteriorCountSplit Λ)) = _
  rw [lintegral_map hF (measurable_exteriorCountSplit Λ),
    Measure.lintegral_compProd (f := fun p => F (exteriorCountSplit Λ p))
      (hF.comp (measurable_exteriorCountSplit Λ))]
  simp only [F, exteriorCountSplit, exteriorCountDatum, Λ, intervalWindow,
    lintegral_const, measure_univ, mul_one]

private theorem CanonicalDLR.exteriorCountReplacement_right_periodicMoment
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL p.1.2 p.2.2|
      ∂exteriorCountReplacementTriple P β hL r) =
      randomCircularPeriodicMoment β (P : Measure Configuration) (fun γ => γ.count (box L)) := by
  let Λ := intervalWindow L hL
  let R := circularReplacementKernel β hL (fun γ => γ.count (box L))
    (Configuration.measurable_count (measurableSet_box L))
  let : IsMarkovKernel R := circularReplacementKernel_markov hD.1 hL _ _
  let E := fun (n : ℕ) η => ENNReal.ofReal |neutralFibrePeriodicError L hL n η|
  have hE n : Measurable (E n) := by
    simpa only [E, Real.norm_eq_abs] using (measurable_neutralFibrePeriodicError hL n).norm.ennreal_ofReal
  let F := fun p : ExteriorCount × Configuration × Configuration => E p.1.2 p.2.2
  have hF : Measurable F := (measurable_marked_observable hE).comp
    (measurable_fst.prodMk measurable_snd.snd)
  rw [← hD.circularReplacementJoint_map_exteriorCount hL hr]
  change (∫⁻ p, F p ∂((P : Measure Configuration) ⊗ₘ R).map (exteriorCountSplit Λ)) = _
  rw [lintegral_map hF (measurable_exteriorCountSplit Λ),
    Measure.lintegral_compProd (f := fun p => F (exteriorCountSplit Λ p))
      (hF.comp (measurable_exteriorCountSplit Λ))]
  exact lintegral_congr fun γ =>
    circularReplacement_periodicError_moment hL (γ.count (box L))

private theorem CanonicalDLR.exteriorCountReplacement_boundary_moment_le
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (∫⁻ p, ENNReal.ofReal |exteriorCountBoundaryPotential L hL r p|
      ∂exteriorCountReplacementTriple P β hL r) ≤ ENNReal.ofReal (boundaryTailMomentSum P β L) := by
  let μ := circularReplacementJoint P β hL
  let ν := exteriorCountReplacementTriple P β hL r
  let F := fun p => ENNReal.ofReal |boundarySideTail .left L p|
  let G := fun p => ENNReal.ofReal |boundarySideTail .right L p|
  have hf : Measurable F := by
    simpa only [F, Real.norm_eq_abs] using (measurable_boundarySideTail .left L).norm.ennreal_ofReal
  have hg : Measurable G := by
    simpa only [G, Real.norm_eq_abs] using (measurable_boundarySideTail .right L).norm.ennreal_ofReal
  have hfg : Measurable (fun p => F p + G p) := hf.add hg
  obtain ⟨_, _, _, _, hBounds⟩ := boundarySideTail_integrable hD.1 hS hI hLinear hCircular
  have hleft := (hBounds hL BoundarySide.left).2.1
  have hright := (hBounds hL BoundarySide.right).2.1
  calc
    _ ≤ ∫⁻ p, (F (exteriorCountRecombine p) + G (exteriorCountRecombine p)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hD.ae_exteriorCountBoundaryPotential_eq_sideTails hL hS hI hLinear hCircular hr]
        with p hp
      rw [hp]
      exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
        (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
    _ = ∫⁻ p, (F p + G p) ∂μ := by
      have hMap : ν.map exteriorCountRecombine = μ :=
        hD.exteriorCountReplacementTriple_map_recombine hL hr
      rw [← hMap, lintegral_map hfg measurable_exteriorCountRecombine]
    _ = _ := by
      rw [lintegral_add_left hf]
      dsimp only [F, G, μ]
      rw [← ofReal_integral_eq_lintegral_ofReal hleft.abs (ae_of_all _ fun _ => abs_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hright.abs (ae_of_all _ fun _ => abs_nonneg _)]
      rw [boundaryTailMomentSum, boundarySideTailFirstMoment, boundarySideTailFirstMoment,
        dite_eq_left hL, dite_eq_left hL]
      exact (ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _)).symm

theorem CanonicalDLR.exteriorCountConditionalEntropy_le_four_moments
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    exteriorCountConditionalEntropy P β hL r ≤
      ENNReal.ofReal (β / 2) * candidatePeriodicErrorFirstMoment P L hL +
      ENNReal.ofReal (β / 2) * randomCircularPeriodicMoment β (P : Measure Configuration)
        (fun γ => γ.count (box L)) +
      ENNReal.ofReal β * weightedDilationFirstMoment P L +
      ENNReal.ofReal β * ENNReal.ofReal (boundaryTailMomentSum P β L) := by
  let E := fun (n : ℕ) η => ENNReal.ofReal |neutralFibrePeriodicError L hL n η|
  let W := fun (n : ℕ) η => ENNReal.ofReal |neutralFibreWeightedStatistic L hL n η|
  have hE n : Measurable (E n) := by
    simpa only [E, Real.norm_eq_abs] using (measurable_neutralFibrePeriodicError hL n).norm.ennreal_ofReal
  have hW n : Measurable (W n) := by
    simpa only [W, Real.norm_eq_abs] using (measurable_neutralFibreWeightedStatistic hL n).norm.ennreal_ofReal
  have h₁ := hD.exteriorCountReplacement_left_lintegral hL hr E hE
  have h₃ := hD.exteriorCountReplacement_left_lintegral hL hr W hW
  simp only [E, neutralFibrePeriodicError_count_restrict] at h₁
  simp only [W, neutralFibreWeightedStatistic_count_restrict] at h₃
  have h := hD.exteriorCountConditionalEntropy_le_envelope hL hr
  rw [lintegral_exteriorCountEntropyEnvelope, h₁, hD.exteriorCountReplacement_right_periodicMoment hL hr, h₃] at h
  rw [weightedDilationFirstMoment, dite_eq_left hL]
  exact h.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hD.exteriorCountReplacement_boundary_moment_le
    hL hS hI hLinear hCircular hr)))

end

end SineBetaDLR

end
