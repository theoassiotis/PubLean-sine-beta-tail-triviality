module

public import SineBetaTailTriviality.OrderedGibbsTransport
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The normalized ordered-sector likelihood of equation (11), evaluated on the image tuple. -/
noncomputable def orderedGibbsLogRatio {n : ℕ} (β : ℝ) (W : BoundedRegion) (ω : ℝ → ℝ)
    (e : ℝ ≃ₜ ℝ) (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (((orderedGibbsDensity β W n ω x / tupleJacobian d x) /
    orderedGibbsDensity β W n ω (tupleTransport e n x)).toReal)

private theorem transportedLLR_eq_orderedGibbsLogRatio_ae {β : ℝ} (W : BoundedRegion)
    (e : ℝ ≃ₜ ℝ) (d : ℝ → ℝ) (hFix : EqOn e id W.carrierᶜ)
    (hd : Measurable d) (hdp : ∀ x, 0 < d x)
    (P : PointProcess) (κ : Kernel Configuration Configuration) [IsMarkovKernel κ]
    {η : Configuration} (hη : η ∈ Configuration.Inside W.carrierᶜ) (n : ℕ)
    (hJac : ((orderedInteriorVolume W n).withDensity (tupleJacobian d)).map
      (tupleTransport e n) = orderedInteriorVolume W n)
    {ω : ℝ → ℝ} (hωm : Measurable ω)
    (hωp : ∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier, 0 < ω x)
    (hZp : 0 < gibbsPartition β W n ω) (hZt : gibbsPartition β W n ω < ⊤)
    (hLaw : κ η = goodExteriorLaw β W η n ω)
    (hLLR : ∀ᵐ γ ∂κ η, llr ((P : Measure Configuration).map (configurationPush e)) P
      (configurationPush e γ) = Real.log ((Kernel.rnDeriv
        (κ.map (configurationPush e)) κ η (configurationPush e γ)).toReal)) :
    ∀ᵐ x ∂orderedInteriorLaw β W n ω,
      llr ((P : Measure Configuration).map (configurationPush e)) P
        (configurationPush e (η.add (Configuration.ofTuple x))) =
        orderedGibbsLogRatio β W ω e d x := by
  let T := configurationPush e
  let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  let q := Kernel.rnDeriv (κ.map T) κ η
  have hg : Measurable g := measurable_glueTuple η n
  have hTm : Measurable T := measurable_configurationPush e
  have hm₁ := (measurable_llr ((P : Measure Configuration).map T) P).comp hTm
  have hm₂ : Measurable (fun γ => Real.log (q (T γ)).toReal) :=
    ((Kernel.measurable_rnDeriv_right _ _ _).comp hTm).ennreal_toReal.log
  have hLaw' : κ η = (orderedInteriorLaw β W n ω).map g :=
    hLaw.trans (goodExteriorLaw_eq_map_orderedDensity β W η n hωm)
  have hLLR' := hLLR
  rw [hLaw'] at hLLR'
  have hPull := (ae_map_iff hg.aemeasurable (measurableSet_eq_fun hm₁ hm₂)).1 hLLR'
  have hRatio := (orderedGibbsTransport_of_jacobian W e d hFix hd hdp κ hη n hJac
    hωm hωp hZp hZt hLaw).2
  filter_upwards [hPull, hRatio] with x hx hr
  change llr ((P : Measure Configuration).map T) P (T (g x)) = orderedGibbsLogRatio β W ω e d x
  change llr ((P : Measure Configuration).map T) P (T (g x)) =
    Real.log (q (T (g x))).toReal at hx
  rw [hx]
  exact congrArg (fun u : ℝ≥0∞ => Real.log u.toReal) hr

/-- Transfer the paired identity of (12)--(13) from fixed-count chambers to the point process.
Here `true` and `false` index the positive and negative signs. -/
theorem HasExteriorDLR.ae_transportedLLR_add_eq_sectorCost {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) (W : BoundedRegion)
    (e : Bool → (ℝ ≃ₜ ℝ)) (d : Bool → ℝ → ℝ)
    (hFix : ∀ b, EqOn (e b) id W.carrierᶜ)
    (hd : ∀ b, Measurable (d b)) (hdp : ∀ b x, 0 < d b x)
    (hJac : ∀ b n, ((orderedInteriorVolume W n).withDensity (tupleJacobian (d b))).map
      (tupleTransport (e b) n) = orderedInteriorVolume W n)
    (C : Configuration → ℝ≥0∞) (hCm : Measurable C)
    (hLocal : ∀ (η : Configuration), η ∈ Configuration.Inside W.carrierᶜ → η.measure {0} = 0 →
      ∀ (n : ℕ) (ω : ℝ → ℝ),
        (∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier,
          0 < ω x ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω x))) →
        0 < gibbsPartition β W n ω → gibbsPartition β W n ω < ⊤ →
        ∀ᵐ x ∂orderedInteriorLaw β W n ω,
          0 ≤ orderedGibbsLogRatio β W ω (e true) (d true) x +
            orderedGibbsLogRatio β W ω (e false) (d false) x ∧
          ENNReal.ofReal (orderedGibbsLogRatio β W ω (e true) (d true) x +
            orderedGibbsLogRatio β W ω (e false) (d false) x) =
            C (η.add (Configuration.ofTuple x))) :
    let TPos := configurationPush (e true)
    let TNeg := configurationPush (e false)
    let μ := (P : Measure Configuration)
    let L := fun γ => llr (μ.map TPos) μ (TPos γ) + llr (μ.map TNeg) μ (TNeg γ)
    μ.map TPos ≪ μ ∧ μ.map TNeg ≪ μ ∧
      ∀ᵐ γ ∂μ, 0 ≤ L γ ∧ ENNReal.ofReal (L γ) = C γ := by
  dsimp only
  let μ := (P : Measure Configuration)
  let π := μ.map W.exterior
  let κ := Γ.exteriorKernel W
  let T := fun b => configurationPush (e b)
  let L := fun γ => llr (μ.map (T true)) μ (T true γ) + llr (μ.map (T false)) μ (T false γ)
  have hm : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  obtain ⟨hκ, N, G, ω, _, hGm, _, hGood0, hData, _⟩ := Γ.isExteriorGibbsKernel W
  have hGood : ∀ᵐ η ∂π, η ∈ G := (ae_map_iff hm.aemeasurable hGm).2 hGood0
  have hAC (b : Bool) : ∀ᵐ η ∂π, (κ.map (T b)) η ≪ κ η := by
    filter_upwards [hGood] with η hη
    obtain ⟨hInside, _, hωm, hω, hZp, hZt, hLaw⟩ := hData η hη
    exact (orderedGibbsTransport_of_jacobian W (e b) (d b) (hFix b) (hd b) (hdp b)
      κ hInside (N η) (hJac b _) hωm (hω.mono fun _ hx => hx.1) hZp hZt hLaw).1
  have hTm (b : Bool) : Measurable (T b) := measurable_configurationPush _
  have hRestrict (b : Bool) (γ : Configuration) : W.exterior (T b γ) = W.exterior γ :=
    restrict_configurationPush_eq_of_eqOn (e b) W.measurable.compl (hFix b) γ
  obtain ⟨hacPos, hLLRPos⟩ := hDLR.llr_map_eq_conditional W (hTm true) (hRestrict true) (hAC true)
  obtain ⟨hacNeg, hLLRNeg⟩ := hDLR.llr_map_eq_conditional W (hTm false) (hRestrict false) (hAC false)
  refine ⟨hacPos, hacNeg, ?_⟩
  have hLm : Measurable L := ((measurable_llr _ _).comp (hTm true)).add
    ((measurable_llr _ _).comp (hTm false))
  have hE : MeasurableSet {γ | 0 ≤ L γ ∧ ENNReal.ofReal (L γ) = C γ} :=
    (measurableSet_le measurable_const hLm).inter (measurableSet_eq_fun hLm.ennreal_ofReal hCm)
  suffices ∀ᵐ γ ∂π.bind κ, 0 ≤ L γ ∧ ENNReal.ofReal (L γ) = C γ by
    rwa [← hDLR.eq_bind_exterior W] at this
  apply Measure.ae_comp_of_ae_ae hE
  filter_upwards [hGood, hLLRPos, hLLRNeg] with η hη hηPos hηNeg
  obtain ⟨hInside, hzero, hωm, hω, hZp, hZt, hLaw⟩ := hData η hη
  let n := N η
  let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  have hLaw' : κ η = (orderedInteriorLaw β W n (ω η)).map g :=
    hLaw.trans (goodExteriorLaw_eq_map_orderedDensity β W η n hωm)
  rw [hLaw']
  apply (ae_map_iff (measurable_glueTuple η n).aemeasurable hE).2
  have hωp := hω.mono fun _ hx => hx.1
  filter_upwards [hLocal η hInside hzero n (ω η) hω hZp hZt,
    transportedLLR_eq_orderedGibbsLogRatio_ae W (e true) (d true) (hFix true) (hd true) (hdp true)
      P κ hInside n (hJac true n) hωm hωp hZp hZt hLaw hηPos,
    transportedLLR_eq_orderedGibbsLogRatio_ae W (e false) (d false) (hFix false) (hd false) (hdp false)
      P κ hInside n (hJac false n) hωm hωp hZp hZt hLaw hηNeg] with x hCost hPos hNeg
  change 0 ≤ L (g x) ∧ ENNReal.ofReal (L (g x)) = C (g x)
  have hBoth := congrArg₂ (fun r s : ℝ => r + s) hPos hNeg
  change L (g x) = _ at hBoth
  rw [hBoth]
  exact hCost

end SineBetaTailTriviality

end
