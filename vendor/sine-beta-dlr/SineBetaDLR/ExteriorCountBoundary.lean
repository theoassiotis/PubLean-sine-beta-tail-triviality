module

public import SineBetaDLR.BoundaryIdentification
public import SineBetaDLR.ExteriorCountReplacement

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

def exteriorCountForget (p : ExteriorCount × Configuration × Configuration) :
    Configuration × Configuration × Configuration :=
  (p.1.1, p.2)

theorem measurable_exteriorCountForget : Measurable exteriorCountForget :=
  measurable_fst.fst.prodMk measurable_snd

theorem measurable_exteriorCount_fixed {α : Type*} [MeasurableSpace α]
    {F : ℕ → Configuration × Configuration × Configuration → α}
    (hF : ∀ j, Measurable (F j)) :
    Measurable (fun p : ExteriorCount × Configuration × Configuration =>
      F p.1.2 (exteriorCountForget p)) :=
  (measurable_from_prod_countable_left (f := fun p => F p.2 p.1) hF).comp
    (measurable_exteriorCountForget.prodMk measurable_fst.snd)

def exteriorCountBoundaryPotential (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (p : ExteriorCount × Configuration × Configuration) : ℝ :=
  boundaryPotential L hL r (fun _ => p.1.2) (exteriorCountForget p)

theorem measurable_exteriorCountBoundaryPotential (L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) : Measurable (exteriorCountBoundaryPotential L hL r) :=
  measurable_exteriorCount_fixed (F := fun j => boundaryPotential L hL r (fun _ => j))
    (fun _ => measurable_boundaryPotential L hL r measurable_const)

def exteriorCountBoundaryCutoff (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (k : ℕ) (p : ExteriorCount × Configuration × Configuration) : ℝ :=
  boundaryPotentialCutoff L hL r (fun _ => p.1.2) k (exteriorCountForget p)

theorem measurable_exteriorCountBoundaryCutoff (L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) (k : ℕ) : Measurable (exteriorCountBoundaryCutoff L hL r k) :=
  measurable_exteriorCount_fixed
    (F := fun j => boundaryPotentialCutoff L hL r (fun _ => j) k)
    (fun _ => measurable_boundaryPotentialCutoff L hL r measurable_const k)

theorem CanonicalDLR.ae_tendsto_exteriorCountBoundaryCutoff {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    ∀ᵐ x ∂exteriorCountReplacementTriple P β hL r,
      Tendsto (fun k => exteriorCountBoundaryCutoff L hL r k x) atTop
        (𝓝 (exteriorCountBoundaryPotential L hL r x)) := by
  let Λ := intervalWindow L hL
  let D : Set (ExteriorCount × Configuration × Configuration) :=
    {x | exteriorCountForget x ∈ boundaryPotentialDomain L hL r (fun _ => x.1.2)}
  have hDmeas : MeasurableSet D := by
    have h : D = ⋃ j : ℕ, exteriorCountForget ⁻¹' boundaryPotentialDomain L hL r (fun _ => j)
        ∩ {x : ExteriorCount × Configuration × Configuration | x.1.2 = j} := by
      ext x
      simp [D]
    rw [h]
    exact MeasurableSet.iUnion fun j =>
      ((measurableSet_boundaryPotentialDomain L hL r measurable_const).preimage
        measurable_exteriorCountForget).inter (measurableSet_eq_fun measurable_fst.snd
          measurable_const)
  have hGood : ∀ᵐ γ ∂(P : Measure Configuration),
      exteriorCountDatum Λ γ ∈ exteriorCountUniformSet Λ r := by
    exact (ae_map_iff (p := fun d => d ∈ exteriorCountUniformSet Λ r)
      (measurable_exteriorCountDatum Λ).aemeasurable
      (measurableSet_exteriorCountUniformSet Λ r)).mp
      (hD.ae_mem_exteriorCountUniformSet Λ (isCompact_box L) hr)
  have hDom : ∀ᵐ x ∂exteriorCountReplacementTriple P β hL r, x ∈ D := by
    rw [← hD.circularReplacementJoint_map_exteriorCount hL hr]
    apply (ae_map_iff (measurable_exteriorCountSplit Λ).aemeasurable hDmeas).mpr
    apply Measure.ae_compProd_of_ae_ae (hDmeas.preimage (measurable_exteriorCountSplit Λ))
    filter_upwards [hGood] with γ hg
    filter_upwards [ae_circularReplacement_mem_fibre hD.1 hL (γ.count (box L))] with Y hY
    exact ⟨hg, γ.restrict_fibre Λ.measurable Λ.bounded, hY⟩
  exact hDom.mono (fun x hx => tendsto_boundaryPotentialCutoff_of_mem hL hr hx)

/-- The two compensated signed tails identify the marked Gibbs cost in (45). -/
theorem CanonicalDLR.ae_exteriorCountBoundaryPotential_eq_sideTails
    {β L : ℝ} {P : PointProcess} (hD : CanonicalDLR β P) (hL : 0 < L)
    (hS : IsStationary P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    (hCircular : LinearCircularArcCountBound β) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    exteriorCountBoundaryPotential L hL r =ᵐ[exteriorCountReplacementTriple P β hL r]
      (fun x => boundarySideTail .left L (exteriorCountRecombine x) +
        boundarySideTail .right L (exteriorCountRecombine x)) := by
  let Λ := intervalWindow L hL
  let μ := circularReplacementJoint P β hL
  let ν := exteriorCountReplacementTriple P β hL r
  let : IsProbabilityMeasure μ := circularReplacementJoint_probability hD.1 hL
  let : IsMarkovKernel (exteriorCountCircularKernel β hL) :=
    exteriorCountCircularKernel_markov hD.1 hL
  let : IsProbabilityMeasure ν := by unfold ν exteriorCountReplacementTriple; infer_instance
  let : SFinite (exteriorTailMeasure L) := by unfold exteriorTailMeasure; infer_instance
  let f := exteriorCountBoundaryCutoff L hL r
  let g := fun x => boundarySideTail .left L (exteriorCountRecombine x) +
    boundarySideTail .right L (exteriorCountRecombine x)
  have hf (k : ℕ) : Measurable (f k) := measurable_exteriorCountBoundaryCutoff L hL r k
  have hg : Measurable g := ((measurable_boundarySideTail .left L).comp
    measurable_exteriorCountRecombine).add ((measurable_boundarySideTail .right L).comp
      measurable_exteriorCountRecombine)
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae
    (fun k => (hf k).aestronglyMeasurable) (hD.ae_tendsto_exteriorCountBoundaryCutoff hL hr)) ?_
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hR : Tendsto (fun p : ℕ => (p : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hTendsto :=
    (tendsto_lintegral_abs_finiteBoundaryApproximation_sub hD.1 hL hS hI hLinear hCircular).comp hR
  obtain ⟨_, _, _, _, hBounds⟩ := boundarySideTail_integrable hD.1 hS hI hLinear hCircular
  have hLtail := (hBounds hL BoundarySide.left).1.prod_right_ae
  have hRtail := (hBounds hL BoundarySide.right).1.prod_right_ae
  change Tendsto (fun k => eLpNorm (f k - g) 1 ν) atTop (𝓝 0)
  apply hTendsto.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hR.eventually (eventually_ge_atTop (2 * L))]
    with k hk₁ hk₂
  rw [eLpNorm_one_eq_lintegral_enorm (((hf k).sub hg).aestronglyMeasurable)]
  have hMap : μ.map (exteriorCountSplit Λ) = ν :=
    hD.circularReplacementJoint_map_exteriorCount hL hr
  rw [← hMap, lintegral_map (((hf k).sub hg).enorm)
    (measurable_exteriorCountSplit Λ)]
  apply lintegral_congr_ae
  filter_upwards [ae_circularReplacementJoint_mem_fibre hD.1 hL,
    ae_circularReplacementJoint_window_endpoints hD.1 hL hI, hLtail, hRtail]
    with x hY hEnds hTL hTR
  have hTail (side : BoundarySide) : Integrable (fun st : ℝ × ℝ =>
      exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
        (boundaryExteriorDiscrepancy side L) (x, st)) (exteriorTailMeasure L) := by
    cases side
    · exact hTL
    · exact hTR
  obtain ⟨hγ0, hγL, hY0, hYL⟩ := hEnds
  have hEq := boundaryPotentialCutoff_eq_finiteBoundaryApproximation_of_split hL hr k ⟨hk₁, hk₂⟩
    x.1 x.2 (n := fun _ => x.1.count (box L)) rfl hY hγ0 hγL hY0 hYL hTail
  change ENNReal.ofReal |finiteBoundaryApproximation L ((k : ℝ) / 2) x -
      (boundarySideTail .left L x + boundarySideTail .right L x)| =
    ‖f k (exteriorCountSplit Λ x) - g (exteriorCountSplit Λ x)‖ₑ
  rw [Real.enorm_eq_ofReal_abs, show f k (exteriorCountSplit Λ x) =
    finiteBoundaryApproximation L ((k : ℝ) / 2) x from hEq]
  dsimp only [g]
  rw [exteriorCountRecombine_split Λ x]

end

end SineBetaDLR

end
