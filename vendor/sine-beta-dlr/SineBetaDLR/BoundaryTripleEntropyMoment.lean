module

public import SineBetaDLR.BoundaryDiscrepancy
public import SineBetaDLR.AveragedEntropy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The compensated boundary difference before the infinite-volume limit.
The two fixed-count exterior costs use the same reference. -/
def boundaryPotentialCutoff (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (p : ℕ) (x : Configuration × Configuration × Configuration) : ℝ :=
  (exteriorPotentialCutoff (intervalWindow L hL) r n p x.1 x.2.2 -
    exteriorPotentialCutoff (intervalWindow L hL) r n p x.1 x.2.1) +
  ((∫ t, intervalPotential L t ∂x.2.2.measure) - ∫ t, intervalPotential L t ∂x.2.1.measure)

theorem measurable_boundaryPotentialCutoff (L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) (p : ℕ) :
    Measurable (boundaryPotentialCutoff L hL r n p) := by
  have hCut := measurable_exteriorPotentialCutoff (intervalWindow L hL) r hn p
  have hIntegral := measurable_counting_integral (continuous_intervalPotential hL).measurable
  exact ((hCut.comp (measurable_fst.prodMk measurable_snd.snd)).sub
    (hCut.comp (measurable_fst.prodMk measurable_snd.fst))).add
      ((hIntegral.comp measurable_snd.snd).sub (hIntegral.comp measurable_snd.fst))

theorem tendsto_boundaryPotentialCutoff_of_mem {L : ℝ} (hL : 0 < L)
    {r : ℕ → Configuration} {n : Configuration → ℕ}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {x : Configuration × Configuration × Configuration}
    (hx : x ∈ boundaryPotentialDomain L hL r n) :
    Tendsto (fun p => boundaryPotentialCutoff L hL r n p x) atTop
      (𝓝 (boundaryPotential L hL r n x)) := by
  obtain ⟨hξ, hX, hY⟩ := hx
  have hLimit := (exteriorPotential_uniform_of_mem (intervalWindow L hL) (isCompact_box L)
    r n x.1 (hr _) hξ).1
  rcases x with ⟨ξ, X, Y⟩
  rw [boundaryPotential_eq_move_add_compensation hL r n ξ X Y hξ hX hY]
  exact ((hLimit.tendsto_at hY).sub (hLimit.tendsto_at hX)).add tendsto_const_nhds

theorem CanonicalDLR.ae_mem_boundaryPotentialDomain
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    ∀ᵐ x ∂circularReplacementTriple P β hL r hn, x ∈ boundaryPotentialDomain L hL r n := by
  let Λ := intervalWindow L hL
  let split : Configuration × Configuration → Configuration × Configuration × Configuration := fun p =>
    (p.1.restrict (box L)ᶜ Λ.measurable.compl, p.1.restrict (box L) Λ.measurable, p.2)
  have hs : Measurable split :=
    ((Configuration.measurable_restrict Λ.measurable.compl).comp measurable_fst).prodMk
      (((Configuration.measurable_restrict Λ.measurable).comp measurable_fst).prodMk measurable_snd)
  have hDomain := measurableSet_boundaryPotentialDomain L hL r hn
  have hExterior := hP.ae_mem_exteriorUniformSet Λ (isCompact_box L) hr hn hCount
  have hGood : ∀ᵐ γ ∂(P : Measure Configuration),
      γ.restrict (box L)ᶜ Λ.measurable.compl ∈ exteriorUniformSet Λ r n :=
    (ae_map_iff (Configuration.measurable_restrict Λ.measurable.compl).aemeasurable
      (measurableSet_exteriorUniformSet Λ r hn)).mp hExterior
  rw [← hP.circularReplacementJoint_map hL hr hn hCount]
  apply (ae_map_iff hs.aemeasurable hDomain).mpr
  apply Measure.ae_compProd_of_ae_ae (hDomain.preimage hs)
  filter_upwards [hGood, hCount] with γ hg hc
  filter_upwards [ae_circularReplacement_mem_fibre hP.1 hL (γ.count (box L))] with Y hY
  exact ⟨hg, hc ▸ γ.restrict_fibre Λ.measurable Λ.bounded, hc ▸ hY⟩

/-- The DLR side of the identification in (45). -/
theorem CanonicalDLR.ae_tendsto_boundaryPotentialCutoff
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    ∀ᵐ x ∂circularReplacementTriple P β hL r hn,
      Tendsto (fun p => boundaryPotentialCutoff L hL r n p x) atTop
        (𝓝 (boundaryPotential L hL r n x)) := by
  filter_upwards [hP.ae_mem_boundaryPotentialDomain hL hr hn hCount] with x hx
  exact tendsto_boundaryPotentialCutoff_of_mem hL hr hx

/-- Reconstruct the original configuration from its exterior and interior,
retaining the independently sampled circular replacement. -/
def boundaryRecombinedPair (p : Configuration × Configuration × Configuration) :
    Configuration × Configuration := (p.1.add p.2.1,p.2.2)

theorem measurable_boundaryRecombinedPair : Measurable boundaryRecombinedPair :=
  (Configuration.measurable_add.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

theorem measurable_boundarySideTail (side : BoundarySide) (L : ℝ) :
    Measurable (boundarySideTail side L) := by
  let : SFinite (exteriorTailMeasure L) := by unfold exteriorTailMeasure; infer_instance
  exact (measurable_exteriorDiscrepancyIntegrand
    (measurable_boundaryInteriorDiscrepancy side L)
    (measurable_boundaryExteriorDiscrepancy side L)).stronglyMeasurable.integral_prod_right'.measurable

/-- Identification (45) once the finite-cutoff Stieltjes approximation
converges in measure to the sum of the signed tails. -/
theorem CanonicalDLR.ae_boundaryPotential_eq_sideTails_of_tendstoInMeasure
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hTail : TendstoInMeasure (circularReplacementTriple P β hL r hn)
      (boundaryPotentialCutoff L hL r n) atTop (fun x =>
        boundarySideTail .left L (boundaryRecombinedPair x) +
          boundarySideTail .right L (boundaryRecombinedPair x))) :
    boundaryPotential L hL r n =ᵐ[circularReplacementTriple P β hL r hn] (fun x =>
      boundarySideTail .left L (boundaryRecombinedPair x) +
        boundarySideTail .right L (boundaryRecombinedPair x)) := by
  have : IsMarkovKernel (circularReplacementKernel β hL n hn) :=
    circularReplacementKernel_markov hP.1 hL n hn
  have : IsProbabilityMeasure (circularReplacementTriple P β hL r hn) := by
    unfold circularReplacementTriple
    infer_instance
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae
    (fun p => (measurable_boundaryPotentialCutoff L hL r hn p).aestronglyMeasurable)
    (hP.ae_tendsto_boundaryPotentialCutoff hL hr hn hCount)) hTail

/-- Absolute first-moment convergence of the finite-cutoff discrepancy is
sufficient for the exact signed identification of the boundary term. -/
theorem CanonicalDLR.ae_boundaryPotential_eq_sideTails_of_lintegral
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hTail : Tendsto (fun p : ℕ => ∫⁻ x, ENNReal.ofReal
      |boundaryPotentialCutoff L hL r n p x -
        (boundarySideTail .left L (boundaryRecombinedPair x) +
          boundarySideTail .right L (boundaryRecombinedPair x))|
      ∂circularReplacementTriple P β hL r hn) atTop (𝓝 0)) :
    boundaryPotential L hL r n =ᵐ[circularReplacementTriple P β hL r hn] (fun x =>
      boundarySideTail .left L (boundaryRecombinedPair x) +
        boundarySideTail .right L (boundaryRecombinedPair x)) := by
  apply hP.ae_boundaryPotential_eq_sideTails_of_tendstoInMeasure hL hr hn hCount
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  let f := boundaryPotentialCutoff L hL r n
  let g := fun x => boundarySideTail .left L (boundaryRecombinedPair x) +
    boundarySideTail .right L (boundaryRecombinedPair x)
  have hg : Measurable g :=
    ((measurable_boundarySideTail .left L).comp measurable_boundaryRecombinedPair).add
      ((measurable_boundarySideTail .right L).comp measurable_boundaryRecombinedPair)
  have hNorm (p : ℕ) : eLpNorm (f p - g) 1 (circularReplacementTriple P β hL r hn) =
      ∫⁻ x, ENNReal.ofReal |f p x - g x| ∂circularReplacementTriple P β hL r hn := by
    rw [eLpNorm_one_eq_lintegral_enorm
      (((measurable_boundaryPotentialCutoff L hL r hn p).sub hg).aestronglyMeasurable)]
    simp only [f, Pi.sub_apply, Real.enorm_eq_ofReal_abs]
  change Tendsto (fun p => eLpNorm (f p - g) 1 (circularReplacementTriple P β hL r hn))
    atTop (𝓝 0)
  simpa only [hNorm] using hTail

/-- The recombined triple has exactly the actual circular replacement joint
law. This uses the proved DLR map, rather than an extra coupling premise. -/
theorem CanonicalDLR.circularReplacementTriple_recombined_map
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (circularReplacementTriple P β hL r hn).map boundaryRecombinedPair =
      circularReplacementJoint P β hL := by
  let split : Configuration × Configuration → Configuration × Configuration × Configuration := fun p =>
    (p.1.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl,
      p.1.restrict (box L) (intervalWindow L hL).measurable,p.2)
  have hs : Measurable split :=
    ((Configuration.measurable_restrict (intervalWindow L hL).measurable.compl).comp measurable_fst).prodMk
      (((Configuration.measurable_restrict (intervalWindow L hL).measurable).comp measurable_fst).prodMk measurable_snd)
  have hid : boundaryRecombinedPair ∘ split = id := by
    funext p
    apply Prod.ext
    · apply Configuration.ext_measure
      change p.1.measure.restrict (box L)ᶜ + p.1.measure.restrict (box L) = p.1.measure
      rw [add_comm]
      exact Measure.restrict_add_restrict_compl (intervalWindow L hL).measurable
    · rfl
  rw [← hP.circularReplacementJoint_map hL hr hn hCount,
    Measure.map_map measurable_boundaryRecombinedPair hs,hid,Measure.map_id]

/-- Exact transfer of either signed side's absolute moment to the triple. -/
theorem CanonicalDLR.circularReplacementTriple_side_moment
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (side : BoundarySide) :
    (∫⁻ p, ENNReal.ofReal |boundarySideTail side L (boundaryRecombinedPair p)|
      ∂circularReplacementTriple P β hL r hn) =
      ∫⁻ p, ENNReal.ofReal |boundarySideTail side L p| ∂circularReplacementJoint P β hL := by
  have hf : Measurable (fun p => ENNReal.ofReal |boundarySideTail side L p|) := by
    simpa only [Real.norm_eq_abs] using (measurable_boundarySideTail side L).norm.ennreal_ofReal
  rw [← lintegral_map' hf.aemeasurable measurable_boundaryRecombinedPair.aemeasurable,
    hP.circularReplacementTriple_recombined_map hL hr hn hCount]

/-- The explicit scalar bound for the boundary contribution in (56). -/
def boundaryTailMomentSum (P : PointProcess) (β L : ℝ) : ℝ :=
  boundarySideTailFirstMoment P β .left L + boundarySideTailFirstMoment P β .right L

theorem boundaryTailMomentSum_nonneg (P : PointProcess) (β L : ℝ) :
    0 ≤ boundaryTailMomentSum P β L := by
  unfold boundaryTailMomentSum boundarySideTailFirstMoment
  split_ifs <;> positivity

/-- Eq. (44) transfers to the actual entropy triple. The only pathwise input
is the displayed domination of the actual boundaryPotential by the two
recombined signed side tails; Eq. (45) itself is not proved here. -/
theorem CanonicalDLR.circularReplacementTriple_boundary_moment_le
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hPath : ∀ᵐ p ∂circularReplacementTriple P β hL r hn,
      |boundaryPotential L hL r n p| ≤
        |boundarySideTail .left L (boundaryRecombinedPair p)| +
          |boundarySideTail .right L (boundaryRecombinedPair p)|) :
    (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL r n p|
      ∂circularReplacementTriple P β hL r hn) ≤ ENNReal.ofReal (boundaryTailMomentSum P β L) := by
  obtain ⟨_,_,_,_,hBounds⟩ := boundarySideTail_integrable hP.1 hS hI hLinear hCircular
  have hleft := (hBounds hL BoundarySide.left).2.1
  have hright := (hBounds hL BoundarySide.right).2.1
  have hf : Measurable (fun p => ENNReal.ofReal |boundarySideTail .left L (boundaryRecombinedPair p)|) := by
    simpa only [Real.norm_eq_abs,Function.comp_def] using ((measurable_boundarySideTail .left L).comp measurable_boundaryRecombinedPair).norm.ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal |boundarySideTail .left L (boundaryRecombinedPair p)| +
        ENNReal.ofReal |boundarySideTail .right L (boundaryRecombinedPair p)|
        ∂circularReplacementTriple P β hL r hn := by
      apply lintegral_mono_ae
      filter_upwards [hPath] with p hp
      exact (ENNReal.ofReal_le_ofReal hp).trans_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      rw [lintegral_add_left hf,
        hP.circularReplacementTriple_side_moment hL hr hn hCount .left,
        hP.circularReplacementTriple_side_moment hL hr hn hCount .right,
        ← ofReal_integral_eq_lintegral_ofReal hleft.abs (ae_of_all _ fun _ => abs_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hright.abs (ae_of_all _ fun _ => abs_nonneg _)]
      rw [boundaryTailMomentSum,boundarySideTailFirstMoment,boundarySideTailFirstMoment,
        dite_eq_left hL,dite_eq_left hL]
      exact (ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _)).symm

/-- Eq. (49) for the sum of the two side-moment bounds. -/
theorem boundaryTailMomentSum_sublinear {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hSub : SublinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) :
    Tendsto (fun L => boundaryTailMomentSum P β L/L) atTop (𝓝 0) := by
  have hl := boundarySideTailFirstMoment_sublinear hβ hS hI hLinear hSub hCircular .left
  have hr := boundarySideTailFirstMoment_sublinear hβ hS hI hLinear hSub hCircular .right
  simpa only [boundaryTailMomentSum,add_div,zero_add] using hl.add hr

/-- The actual triple boundary moment is sublinear once the explicit
pathwise side-tail domination is supplied eventually in `L`. -/
theorem CanonicalDLR.circularReplacementTriple_boundary_moment_sublinear_of_side_domination
    {β : ℝ} {P : PointProcess} (hP : CanonicalDLR β P)
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hSub : SublinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hPath : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∀ᵐ p ∂circularReplacementTriple P β hL (r L hL) (hn L hL),
        |boundaryPotential L hL (r L hL) (n L hL) p| ≤
          |boundarySideTail .left L (boundaryRecombinedPair p)| +
            |boundarySideTail .right L (boundaryRecombinedPair p)|) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL (r L hL) (n L hL) p|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)).toReal/L else 0)
      atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (boundaryTailMomentSum_sublinear hP.1 hS hI hLinear hSub hCircular)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ),hPath] with L hL hp
    rw [dite_eq_left hL]
    have he := hP.circularReplacementTriple_boundary_moment_le hS hI hLinear hCircular hL
      (hr L hL) (hn L hL) (hCount L hL) (hp hL)
    have hr := ENNReal.toReal_le_of_le_ofReal (boundaryTailMomentSum_nonneg P β L) he
    exact div_le_div_of_nonneg_right hr hL.le

end
end SineBetaDLR
end
