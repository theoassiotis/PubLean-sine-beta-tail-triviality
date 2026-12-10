module

public import SineBetaDLR.FiniteBoundaryCutoff
public import SineBetaDLR.FiniteBoundaryOrientedSide
public import SineBetaDLR.SublinearEntropyAssembly

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

def boundarySplitPair (L : ℝ)
    (p : Configuration × Configuration) : Configuration × Configuration × Configuration :=
  (p.1.restrict (box L)ᶜ (measurableSet_box L).compl,
    p.1.restrict (box L) (measurableSet_box L),p.2)

private theorem measurable_boundarySplitPair (L : ℝ) :
    Measurable (boundarySplitPair L) :=
  ((Configuration.measurable_restrict (measurableSet_box L).compl).comp measurable_fst).prodMk
    (((Configuration.measurable_restrict (measurableSet_box L)).comp measurable_fst).prodMk
      measurable_snd)

private theorem boundaryRecombinedPair_split (L : ℝ)
    (p : Configuration × Configuration) : boundaryRecombinedPair (boundarySplitPair L p) = p := by
  apply Prod.ext
  · apply Configuration.ext_measure
    change p.1.measure.restrict (box L)ᶜ + p.1.measure.restrict (box L) = p.1.measure
    rw [add_comm]
    exact Measure.restrict_add_restrict_compl (measurableSet_box L)
  · rfl

/-- The signed two-sided finite-cutoff identity used in the proof of (45).
The removal of the common reference leaves the actual `Y−X` charge. -/
theorem boundaryPotentialCutoff_eq_finiteBoundaryApproximation_of_split
    {L : ℝ} (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) {n : Configuration → ℕ}
    (p : ℕ) (hp : 1 ≤ p ∧ 2*L ≤ (p : ℝ)/2) (γ Y : Configuration)
    (hc : n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hY : Y ∈ Configuration.fibre (box L) (γ.count (box L)))
    (hγ0 : γ.measure {0} = 0) (hγL : γ.measure {L} = 0)
    (hY0 : Y.measure {0} = 0) (hYL : Y.measure {L} = 0)
    (hTail : ∀ side, Integrable (fun st : ℝ × ℝ =>
      exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
        (boundaryExteriorDiscrepancy side L) ((γ,Y),st)) (exteriorTailMeasure L)) :
    boundaryPotentialCutoff L hL r n p (boundarySplitPair L (γ,Y)) =
      finiteBoundaryApproximation L ((p : ℝ)/2) (γ,Y) := by
  let Λ := intervalWindow L hL
  let X := γ.restrict (box L) Λ.measurable
  let R := (p : ℝ)/2
  have hLR : L ≤ R := by dsimp only [R]; linarith [hp.2]
  have hRT : 0 < R-L := by dsimp only [R]; linarith [hp.2]
  have hR : 0 < R := by linarith
  have hCutoff : box L ⊆ cutoff p := by
    rw [box_of_pos hL, cutoff]
    exact Icc_subset_Icc (by linarith [hp.2]) hLR
  have hX : X ∈ Configuration.fibre (box L) (γ.count (box L)) :=
    γ.restrict_fibre Λ.measurable Λ.bounded
  have hXm : X.measure.restrict (box L) = X.measure := Measure.restrict_eq_self_of_ae_mem hX.1
  have hYm : Y.measure.restrict (box L) = Y.measure := Measure.restrict_eq_self_of_ae_mem hY.1
  have hBg := centeredCutoffBackgroundIntegral_sub_eq (R := R) hL hX hY
  have hBg' : finiteBoundaryBackgroundDifference L R (γ,Y) =
      (∫ x, cutoffBackground R x ∂Y.measure) - ∫ x, cutoffBackground R x ∂X.measure := by
    change centeredCutoffBackgroundIntegral L R Y - centeredCutoffBackgroundIntegral L R X = _
    rw [hBg, hXm, hYm]
  have hLeft := finiteBoundaryCenteredInteraction_sub_eq_endpoint_add_tail
    .left hL hR γ Y hY hγ0 hγL hY0 hYL (hTail .left)
  have hRight := finiteBoundaryCenteredInteraction_sub_eq_endpoint_add_tail
    .right hL hRT γ Y hY hγ0 hγL hY0 hYL (hTail .right)
  let E := fun x => ∫ y in cutoff p \ box L, logKernel (x-y) ∂γ.measure
  have hTerm (η : Configuration) (hη : η ∈ Configuration.Inside (box L)) :
      (∫ x, E x ∂η.measure) + (∫ x, intervalPotential L x ∂η.measure) =
        finiteBoundaryCenteredInteraction .left L R γ η +
          finiteBoundaryCenteredInteraction .right L (R-L) γ η +
          ∫ x, cutoffBackground R x ∂η.measure := by
    have hEnd : L + (R-L) = R := by ring
    simpa only [finiteBoundaryCenteredInteraction, finiteBoundaryCenteredPotential,
      finiteBoundaryExteriorSet, logKernel, hEnd, E, R] using
      finiteExteriorInteraction_add_compensation hL (p := p) hLR γ η hγ0 hγL hη
  have hSplit := boundaryPotentialCutoff_split_eq hL hr p ⟨hp.1,hCutoff⟩ γ Y hc hY
  refine hSplit.trans ?_
  change truncatedMove Λ p Y γ +
    ((∫ x, intervalPotential L x ∂Y.measure) - ∫ x, intervalPotential L x ∂X.measure) = _
  have hYm' : Y.measure.restrict Λ.carrier = Y.measure := hYm
  rw [truncatedMove, hYm']
  change ((∫ x, E x ∂Y.measure) - ∫ x, E x ∂X.measure) +
    ((∫ x, intervalPotential L x ∂Y.measure) - ∫ x, intervalPotential L x ∂X.measure) = _
  calc
    _ = ((∫ x, E x ∂Y.measure) + ∫ x, intervalPotential L x ∂Y.measure) -
        ((∫ x, E x ∂X.measure) + ∫ x, intervalPotential L x ∂X.measure) := by ring
    _ = _ := by
      rw [hTerm Y hY.1,hTerm X hX.1]
      unfold finiteBoundaryApproximation finiteBoundarySideApproximation
      rw [← hLeft, ← hRight, hBg']
      ring

/-- `L¹` convergence in the proof of (45), for the actual finite-cutoff
compensated potential and the actual replacement triple. -/
theorem CanonicalDLR.tendsto_lintegral_abs_boundaryPotentialCutoff_sub_sideTails
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    Tendsto (fun p : ℕ => ∫⁻ x, ENNReal.ofReal
      |boundaryPotentialCutoff L hL r n p x -
        (boundarySideTail .left L (boundaryRecombinedPair x) +
          boundarySideTail .right L (boundaryRecombinedPair x))|
      ∂circularReplacementTriple P β hL r hn) atTop (𝓝 0) := by
  let μ := circularReplacementJoint P β hL
  let : IsProbabilityMeasure μ := circularReplacementJoint_probability hD.1 hL
  let : SFinite (exteriorTailMeasure L) := by unfold exteriorTailMeasure; infer_instance
  have hR : Tendsto (fun p : ℕ => (p : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hTendsto := (tendsto_lintegral_abs_finiteBoundaryApproximation_sub hD.1 hL hS hI hLinear hCircular).comp hR
  obtain ⟨_,_,_,_,hBounds⟩ := boundarySideTail_integrable hD.1 hS hI hLinear hCircular
  have hLtail := (hBounds hL BoundarySide.left).1.prod_right_ae
  have hRtail := (hBounds hL BoundarySide.right).1.prod_right_ae
  have hCountJoint : ∀ᵐ p ∂μ,
      n (p.1.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = p.1.count (box L) := by
    have hCount' : ∀ᵐ γ ∂μ.fst,
        n (γ.restrict (box L)ᶜ (measurableSet_box L).compl) = γ.count (box L) := by
      rw [circularReplacementJoint_fst hD.1 hL]
      exact hCount
    exact ae_of_ae_map measurable_fst.aemeasurable hCount'
  apply hTendsto.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hR.eventually (eventually_ge_atTop (2*L))] with p hp₁ hp₂
  have hAbs : Measurable (fun x => ENNReal.ofReal
      |boundaryPotentialCutoff L hL r n p x -
        (boundarySideTail .left L (boundaryRecombinedPair x) +
          boundarySideTail .right L (boundaryRecombinedPair x))|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, Function.comp_apply] using
      ((measurable_boundaryPotentialCutoff L hL r hn p).sub
        (((measurable_boundarySideTail .left L).comp measurable_boundaryRecombinedPair).add
          ((measurable_boundarySideTail .right L).comp measurable_boundaryRecombinedPair))).norm.ennreal_ofReal
  have hMap : μ.map (boundarySplitPair L) = circularReplacementTriple P β hL r hn :=
    hD.circularReplacementJoint_map hL hr hn hCount
  rw [← hMap, lintegral_map hAbs (measurable_boundarySplitPair L)]
  apply lintegral_congr_ae
  filter_upwards [hCountJoint, ae_circularReplacementJoint_mem_fibre hD.1 hL,
    ae_circularReplacementJoint_window_endpoints hD.1 hL hI, hLtail, hRtail] with x hc hY hEnds hTL hTR
  have hTail (side : BoundarySide) : Integrable (fun st : ℝ × ℝ =>
      exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
        (boundaryExteriorDiscrepancy side L) (x,st)) (exteriorTailMeasure L) := by
    cases side
    · exact hTL
    · exact hTR
  obtain ⟨hγ0,hγL,hY0,hYL⟩ := hEnds
  have hEq := boundaryPotentialCutoff_eq_finiteBoundaryApproximation_of_split hL hr p ⟨hp₁,hp₂⟩
    x.1 x.2 hc hY hγ0 hγL hY0 hYL hTail
  change ENNReal.ofReal |finiteBoundaryApproximation L ((p : ℝ)/2) x - _| =
    ENNReal.ofReal |boundaryPotentialCutoff L hL r n p (boundarySplitPair L x) -
      (boundarySideTail .left L (boundaryRecombinedPair (boundarySplitPair L x)) +
        boundarySideTail .right L (boundaryRecombinedPair (boundarySplitPair L x)))|
  rw [boundaryRecombinedPair_split L x, ← hEq]

/-- Equation (45) on the actual triple replacement law. -/
theorem CanonicalDLR.ae_boundaryPotential_eq_sideTails
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    boundaryPotential L hL r n =ᵐ[circularReplacementTriple P β hL r hn] (fun x =>
      boundarySideTail .left L (boundaryRecombinedPair x) +
        boundarySideTail .right L (boundaryRecombinedPair x)) :=
  hD.ae_boundaryPotential_eq_sideTails_of_lintegral hL hr hn hCount
    (hD.tendsto_lintegral_abs_boundaryPotentialCutoff_sub_sideTails hL hS hI hLinear hCircular hr hn hCount)

/-- The averaged entropy is finite for every positive window length,
so its real value in Proposition 7.3 preserves the extended quantity. -/
theorem IsSolution.circularConditionalEntropy_lt_top
    {q β L : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2) (hL : 0 < L)
    (hV : LogarithmicCircularCumulativeBound β) (hCircular : LinearCircularArcCountBound β)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    circularConditionalEntropy P β hL r n < ⊤ := by
  obtain ⟨hI,hLinear,_⟩ := hP.countDiscrepancies hq hq₂
  have hD := hP.2.2
  have h₁ := hD.circularReplacementTriple_candidate_moment_lt_top hL hr hn hCount hP.1 hI hLinear
  have h₂ := circularReplacementTriple_periodicError_moment_lt_top hD.1 hV hI hL r hn hCount
  have h₃ := hD.circularReplacementTriple_weighted_moment_lt_top hL hr hn hCount hP.1 hI hLinear hD.ae_simple
  have hPath : ∀ᵐ x ∂circularReplacementTriple P β hL r hn,
      |boundaryPotential L hL r n x| ≤ |boundarySideTail .left L (boundaryRecombinedPair x)| +
        |boundarySideTail .right L (boundaryRecombinedPair x)| :=
    (hD.ae_boundaryPotential_eq_sideTails hL hP.1 hI hLinear hCircular hr hn hCount).mono
      fun x hx => hx ▸ abs_add_le _ _
  have h₄ := (hD.circularReplacementTriple_boundary_moment_le hP.1 hI hLinear hCircular hL
    hr hn hCount hPath).trans_lt ENNReal.ofReal_lt_top
  refine (hD.circularConditionalEntropy_le_four_moments hL r hr hn hCount).trans_lt ?_
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₃⟩, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₄⟩

/-- Proposition 7.3 after the number matching and the two finite circular
count-variance inputs have been supplied. -/
theorem IsSolution.tendsto_normalized_circularConditionalEntropy
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hCircular : LinearCircularArcCountBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (circularConditionalEntropy P β hL (r L hL) (n L hL)).toReal / L else 0)
      atTop (𝓝 0) := by
  obtain ⟨hI,hLinear,_⟩ := hP.countDiscrepancies hq hq₂
  apply hP.tendsto_normalized_circularConditionalEntropy_of_side_domination hq hq₂ hV hCircular
    r hr n hn hCount
  exact Eventually.of_forall fun L hL =>
    (hP.2.2.ae_boundaryPotential_eq_sideTails hL hP.1 hI hLinear hCircular
      (hr L hL) (hn L hL) (hCount L hL)).mono fun x hx => hx ▸ abs_add_le _ _

end
end SineBetaDLR
end
