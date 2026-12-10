module

public import SineBetaTailTriviality.ProofInputs
public import SineBetaDLR.DLRCircularLimit
public import SineBetaDLR.RigidityFromLinearStatisticSineBeta
public import SineBetaDLR.ExteriorNormalization
public import SineBetaDLR.RigidityInsertionCost
public import SineBetaDLR.MainTheoremFiniteEnergy
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

                                                                                    
def BoundedRegion.toWindow (W : BoundedRegion) (hW : 0 < volume W.carrier) : Window where
  carrier := W.carrier
  measurable := W.measurable
  bounded := W.bounded
  volume_pos := hW

theorem sineBetaLaw_canonicalDLR (β : ℝ) (hβ : 0 < β) :
    CanonicalDLR β (sineBetaLaw β hβ) :=
  (isSineBeta_nativeHuaPickrell β hβ).canonicalDLR hβ

theorem sineBetaLaw_numberRigid (β : ℝ) (hβ : 0 < β) :
    NumberRigid (sineBetaLaw β hβ) :=
  (isSineBeta_nativeHuaPickrell β hβ).numberRigid hβ

/-- The exterior count in the paper exists even for null Borel windows. -/
theorem sineBetaLaw_exists_measurable_exterior_count (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) :
    ∃ N : Configuration → ℕ, Measurable N ∧
      ∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        γ.count W.carrier = N (W.exterior γ) :=
  (sineBetaLaw_numberRigid β hβ).exists_measurable_exterior_count W.measurable W.bounded

/-- Checked fixed-count conditional law before identifying the exterior product. -/
theorem sineBetaLaw_exists_canonical_exteriorKernel (β : ℝ) (hβ : 0 < β)
    (Λ : Window) :
    ∃ (n : Configuration → ℕ) (hn : Measurable n) (r : ℕ → Configuration),
      (∀ j, r j ∈ Configuration.fibre Λ.carrier j ∧ (r j).Simple) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) ∧
      exteriorInteriorLaw (sineBetaLaw β hβ) Λ =
        (exteriorMarginal (sineBetaLaw β hβ) Λ) ⊗ₘ exteriorGibbsKernel β Λ r hn ∧
      (∀ᵐ ξ ∂exteriorMarginal (sineBetaLaw β hβ) Λ,
        ∀ᵐ η ∂exteriorGibbsKernel β Λ r hn ξ,
          η ∈ Configuration.fibre Λ.carrier (n ξ)) :=
  (sineBetaLaw_canonicalDLR β hβ).exists_exteriorGibbsKernel
    (sineBetaLaw_numberRigid β hβ) Λ

/-- Passing from independent uniform labels to Lebesgue labels contributes just
the constant `volume(W)⁻ⁿ`, including in the zero-particle sector. -/
theorem independentCoordinates_uniformOn_eq (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (n : ℕ) :
    independentCoordinates n (SineBetaDLR.uniformOn W.carrier) =
      ((volume W.carrier)⁻¹ ^ n) • labelledInteriorVolume W n := by
  let : IsProbabilityMeasure (SineBetaDLR.uniformOn W.carrier) :=
    uniformOn_probability (W.toWindow hW)
  apply Measure.pi_eq (μ := fun _ : Fin n => SineBetaDLR.uniformOn W.carrier)
  intro s hs
  rw [Measure.smul_apply, labelledInteriorVolume, Measure.pi_pi]
  simp only [SineBetaDLR.uniformOn, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  simp

private theorem map_withDensity_comp {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {μ : Measure α} {ν : Measure δ}
    {f : α → δ} (hf : MeasurePreserving f μ ν) {g : δ → ℝ≥0∞}
    (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  exact hf.setLIntegral_comp_preimage hs hg

/-- The scalar cancellation used to remove both the binomial normalization and
the choice of reference configuration from a labelled Gibbs law. -/
theorem normalized_density_scalar_cancel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤) :
    (c * ∫⁻ x, f x ∂μ)⁻¹ • (c • μ.withDensity f) =
      (∫⁻ x, f x ∂μ)⁻¹ • μ.withDensity f := by
  rw [smul_smul, ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop)]
  congr 1
  calc
    c⁻¹ * (∫⁻ x, f x ∂μ)⁻¹ * c = (∫⁻ x, f x ∂μ)⁻¹ * c⁻¹ * c := by ac_rfl
    _ = _ := ENNReal.inv_mul_cancel_right hc₀ hcTop

/-- Unnormalized binomial reweighting transported to labelled Lebesgue measure.
The only energy premise is the equality of the two densities up to a finite scalar. -/
theorem binomial_withDensity_eq_labelled (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (n : ℕ) (g : Configuration → ℝ≥0∞)
    (hg : Measurable g) (w : (Fin n → ℝ) → ℝ≥0∞)
    (c : ℝ≥0∞) (hcTop : c ≠ ⊤)
    (hDensity : (g ∘ Configuration.ofTuple) =ᵐ[labelledInteriorVolume W n] c • w) :
    (binomial (W.toWindow hW) n).withDensity g =
      (((volume W.carrier)⁻¹ ^ n) * c) •
        ((labelledInteriorVolume W n).withDensity w).map Configuration.ofTuple := by
  have hBinomial : binomial (W.toWindow hW) n =
      ((volume W.carrier)⁻¹ ^ n) •
        (labelledInteriorVolume W n).map Configuration.ofTuple := by
    change (independentCoordinates n (SineBetaDLR.uniformOn W.carrier)).map
      Configuration.ofTuple = _
    rw [independentCoordinates_uniformOn_eq W hW n,
      Measure.map_smul _ (Configuration.measurable_ofTuple n).aemeasurable]
  have hMap : MeasurePreserving (@Configuration.ofTuple n)
      (labelledInteriorVolume W n)
      ((labelledInteriorVolume W n).map Configuration.ofTuple) :=
    ⟨Configuration.measurable_ofTuple n, rfl⟩
  rw [hBinomial, withDensity_smul_measure, ← map_withDensity_comp hMap hg,
    withDensity_congr_ae hDensity, withDensity_smul' c w hcTop,
    Measure.map_smul _ (Configuration.measurable_ofTuple n).aemeasurable, smul_smul]

/-- Exact conversion of the normalized canonical law to the paper's labelled
product density, conditional only on the scalar density identification. -/
theorem canonicalGibbs_eq_labelled_of_density (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (γ : Configuration) (M : Configuration → ℝ)
    (hg : Measurable (gibbsWeight β (W.toWindow hW) M)) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤)
    (hDensity : (gibbsWeight β (W.toWindow hW) M ∘ Configuration.ofTuple)
      =ᵐ[labelledInteriorVolume W (γ.count W.carrier)]
        c • labelledGibbsWeight β ω) :
    canonicalGibbs β (W.toWindow hW) γ M =
      ((gibbsPartition β W (γ.count W.carrier) ω)⁻¹ •
        (labelledInteriorVolume W (γ.count W.carrier)).withDensity
          (labelledGibbsWeight β ω)).map Configuration.ofTuple := by
  let n := γ.count W.carrier
  let d := ((volume W.carrier)⁻¹ ^ n) * c
  have hd₀ : d ≠ 0 := mul_ne_zero (pow_ne_zero _
    (ENNReal.inv_ne_zero.mpr W.bounded.measure_lt_top.ne)) hc₀
  have hdTop : d ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hW.ne')) hcTop
  have hRaw := binomial_withDensity_eq_labelled W hW n
    (gibbsWeight β (W.toWindow hW) M) hg (labelledGibbsWeight β ω) c hcTop hDensity
  have hPartition : partition β (W.toWindow hW) γ M =
      d * gibbsPartition β W n ω := by
    have h := congrArg (fun ν : Measure Configuration => ν univ) hRaw
    simpa only [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (Configuration.measurable_ofTuple n) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      partition, gibbsPartition, n, BoundedRegion.toWindow, d] using h
  unfold canonicalGibbs
  rw [hPartition]
  change (d * gibbsPartition β W n ω)⁻¹ •
    (binomial (W.toWindow hW) n).withDensity (gibbsWeight β (W.toWindow hW) M) = _
  have hCancel : (d * gibbsPartition β W n ω)⁻¹ * d = (gibbsPartition β W n ω)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hd₀) (Or.inl hdTop)]
    calc
      d⁻¹ * (gibbsPartition β W n ω)⁻¹ * d =
          (gibbsPartition β W n ω)⁻¹ * d⁻¹ * d := by ac_rfl
      _ = _ := ENNReal.inv_mul_cancel_right hd₀ hdTop
  rw [hRaw]
  change (d * gibbsPartition β W n ω)⁻¹ •
    (d • ((labelledInteriorVolume W n).withDensity
      (labelledGibbsWeight β ω)).map Configuration.ofTuple) = _
  rw [smul_smul, hCancel, Measure.map_smul _ (Configuration.measurable_ofTuple n).aemeasurable]

/-- Adding back the exterior gives exactly the paper's full labelled law. -/
theorem canonicalGibbs_glue_eq_goodExteriorLaw_of_density (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (γ ξ : Configuration) (M : Configuration → ℝ)
    (hg : Measurable (gibbsWeight β (W.toWindow hW) M)) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤)
    (hDensity : (gibbsWeight β (W.toWindow hW) M ∘ Configuration.ofTuple)
      =ᵐ[labelledInteriorVolume W (γ.count W.carrier)]
        c • labelledGibbsWeight β ω) :
    (canonicalGibbs β (W.toWindow hW) γ M).map (fun η => ξ.add η) =
      goodExteriorLaw β W ξ (γ.count W.carrier) ω := by
  have hGlue : Measurable (fun η : Configuration => ξ.add η) :=
    Configuration.measurable_add.comp (measurable_const.prodMk measurable_id)
  rw [canonicalGibbs_eq_labelled_of_density β W hW γ M hg ω c hc₀ hcTop hDensity,
    Measure.map_map hGlue (Configuration.measurable_ofTuple _)]
  rfl

@[simp] theorem gibbsPartition_zero (β : ℝ) (W : BoundedRegion) (ω : ℝ → ℝ) :
    gibbsPartition β W 0 ω = 1 := by
  simp [gibbsPartition, labelledGibbsWeight, labelledInteriorVolume]

/-- The specified product law has the correct fallback-free zero sector for
every window, including windows of zero Lebesgue volume. -/
@[simp] theorem goodExteriorLaw_zero (β : ℝ) (W : BoundedRegion)
    (ξ : Configuration) (ω : ℝ → ℝ) :
    goodExteriorLaw β W ξ 0 ω = Measure.dirac ξ := by
  have hAdd : ξ.add (Configuration.ofTuple (n := 0) Fin.elim0) = ξ := by
    apply Configuration.ext_measure
    simp [Configuration.add, Configuration.ofTuple]
  simp only [goodExteriorLaw, gibbsPartition_zero, inv_one, one_smul]
  have hw : (labelledGibbsWeight β ω : (Fin 0 → ℝ) → ℝ≥0∞) = 1 := by
    funext x
    simp [labelledGibbsWeight]
  have hGlue : Measurable (fun x : Fin 0 → ℝ => ξ.add (Configuration.ofTuple x)) :=
    Configuration.measurable_add.comp
      (measurable_const.prodMk (Configuration.measurable_ofTuple 0))
  rw [hw, withDensity_one, labelledInteriorVolume,
    Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ),
    Measure.map_dirac' hGlue, hAdd]

/-- A joint exterior/interior disintegration gives the paper's conditional
identity once the full kernel is identified almost everywhere. -/
theorem exteriorDLR_window_of_compProd {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hJoint : exteriorInteriorLaw P (W.toWindow hW) =
      (exteriorMarginal P (W.toWindow hW)) ⊗ₘ K)
    (hGlue : ∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
      Γ.exteriorKernel W ξ = (K ξ).map (fun η => ξ.add η))
    (A B : Set Configuration) (hA : MeasurableSet A)
    (hB : @MeasurableSet Configuration (exteriorSigma W.carrier) B) :
    (∫⁻ γ in B, Γ.window W γ A ∂(P : Measure Configuration)) =
      (P : Measure Configuration) (A ∩ B) := by
  rw [exteriorSigma_eq_comap_restrict W.measurable] at hB
  obtain ⟨D, hD, rfl⟩ := hB
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  let T : Set (Configuration × Configuration) :=
    {p | p.1 ∈ D ∧ p.1.add p.2 ∈ A}
  have hT : MeasurableSet T :=
    (hD.preimage measurable_fst).inter (hA.preimage Configuration.measurable_add)
  have hReconstruct (γ : Configuration) :
      (W.exterior γ).add (γ.restrict W.carrier W.measurable) = γ := by
    apply Configuration.ext_measure
    change γ.measure.restrict W.carrierᶜ + γ.measure.restrict W.carrier = γ.measure
    rw [add_comm, Measure.restrict_add_restrict_compl W.measurable]
  have hEval : exteriorInteriorLaw P (W.toWindow hW) T =
      (P : Measure Configuration) (A ∩ (W.exterior ⁻¹' D)) := by
    change ((P : Measure Configuration).map (fun γ =>
      (W.exterior γ, γ.restrict W.carrier W.measurable))) T = _
    rw [Measure.map_apply (hExt.prodMk (Configuration.measurable_restrict W.measurable)) hT]
    congr 1
    ext γ
    simp only [mem_preimage, T, mem_ofPred_eq]
    rw [hReconstruct]
    exact and_comm
  have hKernel : (fun ξ => K ξ (Prod.mk ξ ⁻¹' T)) =ᵐ[
      exteriorMarginal P (W.toWindow hW)]
      D.indicator (fun ξ => Γ.exteriorKernel W ξ A) := by
    filter_upwards [hGlue] with ξ hξ
    by_cases hξD : ξ ∈ D
    · rw [indicator_of_mem hξD, hξ,
        Measure.map_apply (show Measurable (fun η : Configuration => ξ.add η) from
          Configuration.measurable_add.comp (measurable_const.prodMk measurable_id)) hA]
      congr 1
      ext η
      simp [T, hξD]
    · have hEmpty : Prod.mk ξ ⁻¹' T = ∅ := by ext η; simp [T, hξD]
      simp [hEmpty, hξD]
  have hMap : (∫⁻ γ in W.exterior ⁻¹' D, Γ.window W γ A ∂(P : Measure Configuration)) =
      ∫⁻ ξ, D.indicator (fun ξ => Γ.exteriorKernel W ξ A) ξ
        ∂exteriorMarginal P (W.toWindow hW) := by
    change (∫⁻ γ in W.exterior ⁻¹' D, Γ.window W γ A ∂(P : Measure Configuration)) =
      ∫⁻ ξ, D.indicator (fun ξ => Γ.exteriorKernel W ξ A) ξ
        ∂(P : Measure Configuration).map W.exterior
    rw [← lintegral_indicator (hD.preimage hExt), lintegral_map
        (((Γ.exteriorKernel W).measurable_coe hA).indicator hD)
        hExt]
    rfl
  change (∫⁻ γ in W.exterior ⁻¹' D, Γ.window W γ A ∂(P : Measure Configuration)) =
    (P : Measure Configuration) (A ∩ (W.exterior ⁻¹' D))
  rw [hMap, ← lintegral_congr_ae hKernel, ← Measure.compProd_apply hT, ← hJoint, hEval]

/-- Only the product identification remains after checked canonical DLR and
rigidity have produced the interior kernel. -/
theorem exteriorDLR_window_of_ae_eq_canonical {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Γ : PaperGibbsSpecification β P)
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre W.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration), n (W.exterior γ) = γ.count W.carrier)
    (hGlue : ∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
      Γ.exteriorKernel W ξ = (exteriorGibbsKernel β (W.toWindow hW) r hn ξ).map
        (fun η => ξ.add η))
    (A B : Set Configuration) (hA : MeasurableSet A)
    (hB : @MeasurableSet Configuration (exteriorSigma W.carrier) B) :
    (∫⁻ γ in B, Γ.window W γ A ∂(P : Measure Configuration)) =
      (P : Measure Configuration) (A ∩ B) :=
  exteriorDLR_window_of_compProd Γ W hW _
    (hP.exteriorInteriorLaw_eq_compProd (W.toWindow hW) hr hn hCount) hGlue A B hA hB

/-- Null windows do not require a canonical positive-volume window or any
additional product-limit argument. -/
theorem ae_exterior_eq_self_of_volume_zero {P : PointProcess}
    (hP : UnitIntensity P) (W : BoundedRegion) (hW : volume W.carrier = 0) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      γ.count W.carrier = 0 ∧ W.exterior γ = γ := by
  have hMass : ∀ᵐ γ ∂(P : Measure Configuration), γ.measure W.carrier = 0 :=
    (lintegral_eq_zero_iff (Configuration.measurable_apply W.measurable)).mp
      ((hP W.carrier W.measurable W.bounded).trans hW)
  filter_upwards [hMass] with γ hγ
  constructor
  · have h := γ.measure_eq_count W.measurable W.bounded
    rw [hγ] at h
    exact_mod_cast h.symm
  · apply Configuration.ext_measure
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hγ

theorem PaperGibbsSpecification.ae_window_dirac_of_volume_zero {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : UnitIntensity P)
    (W : BoundedRegion) (hW : volume W.carrier = 0) :
    ∀ᵐ γ ∂(P : Measure Configuration), Γ.window W γ = Measure.dirac γ := by
  rcases Γ.isExteriorGibbsKernel W with ⟨_, N, good, ω, _, _, hCount, hGood, hFormula, _⟩
  filter_upwards [ae_exterior_eq_self_of_volume_zero hP W hW, hCount, hGood]
    with γ hγ hc hg
  have hn : N (W.exterior γ) = 0 := hc.symm.trans hγ.1
  rcases hFormula (W.exterior γ) hg with ⟨_, _, _, _, _, _, hκ⟩
  change Γ.exteriorKernel W (W.exterior γ) = Measure.dirac γ
  rw [hκ, hn, goodExteriorLaw_zero, hγ.2]

theorem exteriorDLR_window_of_volume_zero {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : UnitIntensity P)
    (W : BoundedRegion) (hW : volume W.carrier = 0)
    (A B : Set Configuration) (hA : MeasurableSet A) :
    (∫⁻ γ in B, Γ.window W γ A ∂(P : Measure Configuration)) =
      (P : Measure Configuration) (A ∩ B) := by
  calc
    _ = ∫⁻ γ in B, A.indicator (fun _ => (1 : ℝ≥0∞)) γ ∂(P : Measure Configuration) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (Γ.ae_window_dirac_of_volume_zero hP W hW)] with γ hγ
      rw [hγ, Measure.dirac_apply' _ hA]
      rfl
    _ = _ := by rw [lintegral_indicator hA]; simp [Measure.restrict_apply hA]

/-- The exact all-window disintegration reduces to identifying the positive-volume
canonical kernels with the normalized exterior product kernels. -/
theorem hasExteriorDLR_of_ae_eq_canonical {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hI : UnitIntensity P)
    (Γ : PaperGibbsSpecification β P)
    (hIdentify : ∀ (W : BoundedRegion) (hW : 0 < volume W.carrier),
      ∃ (n : Configuration → ℕ) (hn : Measurable n) (r : ℕ → Configuration),
        (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
        (∀ᵐ γ ∂(P : Measure Configuration), n (W.exterior γ) = γ.count W.carrier) ∧
        (∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
          Γ.exteriorKernel W ξ = (exteriorGibbsKernel β (W.toWindow hW) r hn ξ).map
            (fun η => ξ.add η))) : HasExteriorDLR Γ := by
  intro W A B hA hB
  by_cases hW : 0 < volume W.carrier
  · obtain ⟨n, hn, r, hr, hc, hGlue⟩ := hIdentify W hW
    exact exteriorDLR_window_of_ae_eq_canonical hP Γ W hW hr hn hc hGlue A B hA hB
  · exact exteriorDLR_window_of_volume_zero Γ hI W (nonpos_iff_eq_zero.mp (not_lt.mp hW)) A B hA

theorem sineBetaLaw_hasPaperDisintegration_of_ae_eq_canonical (β : ℝ) (hβ : 0 < β)
    (Γ : PaperGibbsSpecification β (sineBetaLaw β hβ))
    (hIdentify : ∀ (W : BoundedRegion) (hW : 0 < volume W.carrier),
      ∃ (n : Configuration → ℕ) (hn : Measurable n) (r : ℕ → Configuration),
        (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
        (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
          n (W.exterior γ) = γ.count W.carrier) ∧
        (∀ᵐ ξ ∂exteriorMarginal (sineBetaLaw β hβ) (W.toWindow hW),
          Γ.exteriorKernel W ξ = (exteriorGibbsKernel β (W.toWindow hW) r hn ξ).map
            (fun η => ξ.add η))) :
    HasPaperDisintegration β (sineBetaLaw β hβ) :=
  ⟨Γ, hasExteriorDLR_of_ae_eq_canonical (sineBetaLaw_canonicalDLR β hβ)
    ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ) Γ hIdentify⟩

/-- Finite atomic logarithmic products, with multiplicities retained. -/
theorem finiteConfiguration_product_eq_exp (γ : Configuration)
    {S : Set ℝ} (hS : MeasurableSet S) (hInside : γ ∈ Configuration.Inside S)
    {n : ℕ} (hCount : γ.measure S = n) (f : ℝ → ℝ)
    (hf : ∀ u, γ.measure {u} ≠ 0 → 0 < f u) (β : ℝ) :
    (∏ᶠ u : ℝ, (f u ^ β) ^ γ.count {u}) =
      Real.exp (β * ∫ u, Real.log (f u) ∂γ.measure) := by
  classical
  obtain ⟨X, _, hNat, hX⟩ := γ.exists_finset_sum_smul_dirac_of_inside hS hInside hCount
  have hZero (u : ℝ) (hu : u ∉ X) : γ.measure {u} = 0 := by
    rw [hX, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
    simp [show v ≠ u by intro h; exact hu (h ▸ hv)]
  have hSupp : Function.mulSupport (fun u => (f u ^ β) ^ γ.count {u}) ⊆ (X : Set ℝ) := by
    intro u hu
    by_contra hnot
    have hz : γ.count {u} = 0 := by simp [Configuration.count, hZero u hnot]
    exact hu (by simp [hz])
  rw [finprod_eq_prod_of_mulSupport_subset _ hSupp]
  have hInt : (∫ u, Real.log (f u) ∂γ.measure) =
      ∑ u ∈ X, (γ.count {u} : ℝ) * Real.log (f u) := by
    rw [hX, integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [integral_smul_measure, integral_dirac]
      rw [γ.measure_eq_count (measurableSet_singleton u) Bornology.isBounded_singleton,
        ENNReal.toReal_natCast, smul_eq_mul]
    · intro u hu
      obtain ⟨k, _, hk⟩ := hNat u hu
      rw [hk]
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hInt, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro u hu
  have hpos : 0 < f u := by
    apply hf
    obtain ⟨k, hk, hmass⟩ := hNat u hu
    rw [hmass]
    exact_mod_cast hk.ne'
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_nat_mul]
  congr 1
  ring

                                                                                                    
theorem exteriorWeightCutoff_eq_exp_integral (β : ℝ) (η : Configuration) (x : ℝ) (m : ℕ)
    (hx : η.measure {x} = 0) :
    exteriorWeightCutoff β η x m = Real.exp (β *
      ∫ u in Icc (-(m : ℝ)) (m : ℝ), Real.log |1 - x / u| ∂η.measure) := by
  classical
  let S := Icc (-(m : ℝ)) (m : ℝ)
  let ξ := η.restrict S measurableSet_Icc
  have hAtoms (u : ℝ) : ξ.count {u} = if |u| ≤ (m : ℝ) then η.count {u} else 0 := by
    have hmem : u ∈ S ↔ |u| ≤ (m : ℝ) := abs_le.symm
    by_cases hu : |u| ≤ (m : ℝ)
    · simp [ξ, Configuration.count, Configuration.restrict, Measure.restrict_apply,
        hmem, hu]
    · simp [ξ, Configuration.count, Configuration.restrict, Measure.restrict_apply,
        hmem, hu]
  have hProd : exteriorWeightCutoff β η x m =
      ∏ᶠ u : ℝ, (|1 - x / u| ^ β) ^ ξ.count {u} := by
    apply finprod_congr
    intro u
    rw [hAtoms]
    by_cases hu : |u| ≤ (m : ℝ) <;> simp [hu]
  rw [hProd]
  have hξx : ξ.measure {x} = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (μ := η.measure) (s := S) {x}).trans_eq hx
  have hPos (u : ℝ) (hu : ξ.measure {u} ≠ 0) : 0 < |1 - x / u| := by
    apply abs_pos.mpr
    by_cases hu0 : u = 0
    · simp [hu0]
    · intro hz
      have hxu : x = u := (div_eq_one_iff_eq hu0).mp (by linarith)
      exact hu (hxu ▸ hξx)
  exact finiteConfiguration_product_eq_exp ξ measurableSet_Icc
    (η.restrict_inside measurableSet_Icc)
    (η.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)).2
    (fun u => |1 - x / u|) hPos β

theorem log_ratio_eq_logKernel_sub {x u : ℝ} (hu : u ≠ 0) (hxu : x ≠ u) :
    Real.log |1 - x / u| = -(logKernel (x - u) - logKernel u) := by
  have hdiff : u - x ≠ 0 := sub_ne_zero.mpr hxu.symm
  rw [show 1 - x / u = (u - x) / u by field_simp,
    Real.log_abs, Real.log_div hdiff hu]
  simp only [logKernel, Real.log_abs]
  rw [show u - x = -(x - u) by ring, Real.log_neg_eq_log]
  ring

theorem exteriorWeightCutoff_eq_exp_logKernel (β : ℝ) (η : Configuration) (x : ℝ) (m : ℕ)
    (hx : η.measure {x} = 0) (h0 : η.measure {0} = 0) :
    exteriorWeightCutoff β η x m = Real.exp (-β *
      ∫ u in Icc (-(m : ℝ)) (m : ℝ), logKernel (x - u) - logKernel u ∂η.measure) := by
  rw [exteriorWeightCutoff_eq_exp_integral β η x m hx]
  have h0ae : ∀ᵐ u ∂η.measure, u ≠ 0 := by
    rw [ae_iff]
    simpa using h0
  have hxae : ∀ᵐ u ∂η.measure, x ≠ u := by
    rw [ae_iff]
    simpa [eq_comm] using hx
  have hInt : (∫ u in Icc (-(m : ℝ)) (m : ℝ), Real.log |1 - x / u| ∂η.measure) =
      -(∫ u in Icc (-(m : ℝ)) (m : ℝ), logKernel (x - u) - logKernel u ∂η.measure) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h0ae, ae_restrict_of_ae hxae] with u hu hxu
    exact log_ratio_eq_logKernel_sub hu hxu
  rw [hInt]
  congr 1
  ring

/-- Uniform canonical move convergence supplies the actual positive exterior-product limit
on a window containing the origin, whenever its observed sector is nonempty. -/
theorem exists_exteriorWeight_limit_on_window_of_isMoveLimit
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit Λ γ M) (hZero : 0 ∈ Λ.carrier)
    (hn : 0 < γ.count Λ.carrier) {x : ℝ} (hx : x ∈ Λ.carrier) (β : ℝ) :
    ∃ w : ℝ, 0 < w ∧ Tendsto
      (exteriorWeightCutoff β (γ.restrict Λ.carrierᶜ Λ.measurable.compl) x) atTop (𝓝 w) := by
  let n := γ.count Λ.carrier
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let X := Configuration.ofTuple (fun _ : Fin n => x)
  have hξint : ξ.restrict Λ.carrier Λ.measurable = Configuration.ofTuple (n := 0) Fin.elim0 := by
    apply Configuration.ext_measure
    change (γ.measure.restrict Λ.carrierᶜ).restrict Λ.carrier = _
    rw [Measure.restrict_restrict Λ.measurable, inter_compl_self]
    simp [Configuration.ofTuple]
  have hAddZero (η : Configuration) : η.add (ξ.restrict Λ.carrier Λ.measurable) = η := by
    rw [hξint]
    apply Configuration.ext_measure
    simp [Configuration.add, Configuration.ofTuple]
  have hExt : ξ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl := by
    apply Configuration.ext_measure
    exact Measure.restrict_restrict_of_subset (Subset.refl _)
  have hX : X.add (ξ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier) := by
    rw [hAddZero]
    exact ofTuple_mem_fibre _ (fun _ => hx)
  have hLimit := hM.tendsto_anchoredInsertion_integral_of_tuple
    (fun _ : Fin n => x) (fun _ => hx) hZero hExt hX
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let L := (insertionTail Λ X (insertionOrigin n) ξ).toReal
  have hSingle : Tendsto (fun k : ℕ =>
      ∫ u in Icc (-(k : ℝ)) k, logKernel (x - u) - logKernel u ∂ξ.measure)
      atTop (𝓝 (L / n)) := by
    have h := hLimit.div_const (n : ℝ)
    convert h using 1
    · funext k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [integral_const_mul]
      exact (mul_div_cancel_left₀ _ hnReal).symm
  have hAtom (y : ℝ) (hy : y ∈ Λ.carrier) : ξ.measure {y} = 0 := by
    change γ.measure.restrict Λ.carrierᶜ {y} = 0
    rw [Measure.restrict_apply (measurableSet_singleton y),
      Set.singleton_inter_of_notMem (by simpa using hy), measure_empty]
  refine ⟨Real.exp (-β * (L / n)), Real.exp_pos _, ?_⟩
  have h := Real.continuous_exp.continuousAt.tendsto.comp (hSingle.const_mul (-β))
  exact h.congr (fun k => (exteriorWeightCutoff_eq_exp_logKernel β ξ x k
    (hAtom x hx) (hAtom 0 hZero)).symm)

theorem ae_exteriorWeight_limits_of_canonicalDLR {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hZero : 0 ∈ Λ.carrier) :
    ∀ᵐ γ ∂(P : Measure Configuration), 0 < γ.count Λ.carrier →
      ∀ x ∈ Λ.carrier, ∃ w : ℝ, 0 < w ∧ Tendsto
        (exteriorWeightCutoff β (γ.restrict Λ.carrierᶜ Λ.measurable.compl) x)
        atTop (𝓝 w) := by
  obtain ⟨A, K, _, hA, _, _, hAdmissible, _⟩ := hP.2 Λ
  filter_upwards [hA] with γ hγ hn x hx
  obtain ⟨M, hM, _, _, _⟩ := hAdmissible γ hγ
  exact exists_exteriorWeight_limit_on_window_of_isMoveLimit hM hZero hn hx β

theorem exteriorWeightCutoff_hasFiniteMulSupport (β : ℝ) (η : Configuration) (x : ℝ) (m : ℕ) :
    Function.HasFiniteMulSupport (fun u : ℝ =>
      if |u| ≤ (m : ℝ) then (|1 - x / u| ^ β) ^ η.count {u} else 1) := by
  classical
  let S := Icc (-(m : ℝ)) (m : ℝ)
  let ξ := η.restrict S measurableSet_Icc
  obtain ⟨X, _, _, hX⟩ := ξ.exists_finset_sum_smul_dirac_of_inside
    measurableSet_Icc (η.restrict_inside measurableSet_Icc)
    (η.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)).2
  apply X.finite_toSet.subset
  intro u hu
  by_contra hnot
  have hξ0 : ξ.measure {u} = 0 := by
    rw [hX, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
    simp [show v ≠ u by intro h; exact hnot (h ▸ hv)]
  by_cases hBound : |u| ≤ (m : ℝ)
  · have hmem : u ∈ S := abs_le.mp hBound
    have hη0 : η.measure {u} = 0 := by
      simpa [ξ, Configuration.restrict, Measure.restrict_apply,
        Set.singleton_inter_of_mem hmem] using hξ0
    have hc : η.count {u} = 0 := by simp [Configuration.count, hη0]
    exact hu (by simp [hBound, hc])
  · exact hu (by simp [hBound])

theorem exteriorWeightCutoff_add (β : ℝ) (η ξ : Configuration) (x : ℝ) (m : ℕ) :
    exteriorWeightCutoff β (η.add ξ) x m =
      exteriorWeightCutoff β η x m * exteriorWeightCutoff β ξ x m := by
  classical
  have hCount (u : ℝ) : (η.add ξ).count {u} = η.count {u} + ξ.count {u} := by
    have hm : ((η.add ξ).count {u} : ℝ≥0∞) =
        (η.count {u} : ℝ≥0∞) + ξ.count {u} := by
      rw [← (η.add ξ).measure_eq_count (measurableSet_singleton u) Bornology.isBounded_singleton,
        ← η.measure_eq_count (measurableSet_singleton u) Bornology.isBounded_singleton,
        ← ξ.measure_eq_count (measurableSet_singleton u) Bornology.isBounded_singleton]
      rfl
    exact_mod_cast hm
  rw [exteriorWeightCutoff, exteriorWeightCutoff, exteriorWeightCutoff,
    ← finprod_mul_distrib (exteriorWeightCutoff_hasFiniteMulSupport β η x m)
      (exteriorWeightCutoff_hasFiniteMulSupport β ξ x m)]
  apply finprod_congr
  intro u
  by_cases hu : |u| ≤ (m : ℝ) <;> simp [hu, hCount, pow_add]

theorem exists_exteriorWeight_limit_of_inside (β : ℝ) (η : Configuration) (x : ℝ)
    {S : Set ℝ} (hb : Bornology.IsBounded S)
    (hInside : η ∈ Configuration.Inside S) (hx : η.measure {x} = 0) :
    ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 w) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hSub : ∀ m : ℕ, N ≤ m → S ⊆ Icc (-(m : ℝ)) m := by
    intro m hm y hy
    apply abs_le.mp
    calc
      |y| = ‖y‖ := (Real.norm_eq_abs y).symm
      _ ≤ R := hR y hy
      _ ≤ (m : ℝ) := hN.le.trans (by exact_mod_cast hm)
  let w := Real.exp (β * ∫ u, Real.log |1 - x / u| ∂η.measure)
  refine ⟨w, Real.exp_pos _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [exteriorWeightCutoff_eq_exp_integral β η x m hx]
  have hCut : η.measure.restrict (Icc (-(m : ℝ)) m) = η.measure :=
    Measure.restrict_eq_self_of_ae_mem (Filter.Eventually.mono
      (show ∀ᵐ u ∂η.measure, u ∈ S from hInside) (fun _ hu => hSub m hm hu))
  rw [hCut]

theorem exterior_eq_add_finite_restriction (γ : Configuration) (W : BoundedRegion)
    (Λ : Window) (hSub : W.carrier ⊆ Λ.carrier) :
    W.exterior γ = (γ.restrict Λ.carrierᶜ Λ.measurable.compl).add
      (γ.restrict (Λ.carrier \ W.carrier) (Λ.measurable.diff W.measurable)) := by
  apply Configuration.ext_measure
  change γ.measure.restrict W.carrierᶜ = γ.measure.restrict Λ.carrierᶜ +
    γ.measure.restrict (Λ.carrier \ W.carrier)
  have hUnion : Λ.carrierᶜ ∪ (Λ.carrier \ W.carrier) = W.carrierᶜ := by
    ext y
    simp only [mem_union, mem_compl_iff, Set.mem_sdiff]
    constructor
    · rintro (hy | ⟨_, hy⟩)
      · exact fun hw => hy (hSub hw)
      · exact hy
    · intro hy
      by_cases h : y ∈ Λ.carrier
      · exact Or.inr ⟨h, hy⟩
      · exact Or.inl h
  rw [← hUnion, Measure.restrict_union]
  · exact disjoint_compl_left.mono_right sdiff_subset
  · exact Λ.measurable.diff W.measurable

theorem exists_exteriorWeight_limit_of_containing_isMoveLimit
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit Λ γ M) (hZero : 0 ∈ Λ.carrier)
    (hn : 0 < γ.count Λ.carrier) (W : BoundedRegion) (hSub : W.carrier ⊆ Λ.carrier)
    {x : ℝ} (hx : x ∈ W.carrier) (β : ℝ) :
    ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop (𝓝 w) := by
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let ζ := γ.restrict (Λ.carrier \ W.carrier) (Λ.measurable.diff W.measurable)
  obtain ⟨w, hw, hLim⟩ := exists_exteriorWeight_limit_on_window_of_isMoveLimit
    hM hZero hn (hSub hx) β
  have hζx : ζ.measure {x} = 0 := by
    change γ.measure.restrict (Λ.carrier \ W.carrier) {x} = 0
    rw [Measure.restrict_apply (measurableSet_singleton x),
      Set.singleton_inter_of_notMem (by simp [hx]), measure_empty]
  obtain ⟨v, hv, hFin⟩ := exists_exteriorWeight_limit_of_inside β ζ x
    (Λ.bounded.subset sdiff_subset) (γ.restrict_inside (Λ.measurable.diff W.measurable)) hζx
  refine ⟨w * v, mul_pos hw hv, (hLim.mul hFin).congr ?_⟩
  intro m
  rw [exterior_eq_add_finite_restriction γ W Λ hSub, exteriorWeightCutoff_add]

/-- Countable origin-containing windows used only for the product-limit proof. -/
def originWindow (k : ℕ) : Window where
  carrier := Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc _ _
  volume_pos := by
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_pos.mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem originWindow_zero_mem (k : ℕ) : 0 ∈ (originWindow k).carrier := by
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem originWindow_monotone : Monotone (fun k => (originWindow k).carrier) := by
  intro k l hkl
  have h : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
  apply Icc_subset_Icc <;> linarith

theorem iUnion_originWindow : (⋃ k, (originWindow k).carrier) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := exists_nat_gt |x|
  refine ⟨k, ?_⟩
  apply abs_le.mp
  linarith

theorem exists_originWindow_containing (W : BoundedRegion) :
    ∃ k, W.carrier ⊆ (originWindow k).carrier := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp W.bounded
  obtain ⟨k, hk⟩ := exists_nat_gt R
  refine ⟨k, fun x hx => ?_⟩
  apply abs_le.mp
  have h := hR x hx
  rw [Real.norm_eq_abs] at h
  linarith

theorem exists_originWindow_count_pos (γ : Configuration) (hγ : γ.measure ≠ 0) :
    ∃ k, 0 < γ.count (originWindow k).carrier := by
  by_contra! h
  have hMass (k : ℕ) : γ.measure (originWindow k).carrier = 0 := by
    rw [γ.measure_eq_count (originWindow k).measurable (originWindow k).bounded]
    simp [Nat.eq_zero_of_le_zero (h k)]
  have hu : γ.measure univ = 0 := by
    rw [← iUnion_originWindow]
    exact measure_iUnion_null hMass
  exact hγ (Measure.measure_univ_eq_zero.mp hu)

theorem exists_exteriorWeight_limit_of_origin_moves (β : ℝ) (γ : Configuration)
    (hMoves : ∀ k, ∃ M : Configuration → ℝ, IsMoveLimit (originWindow k) γ M)
    (W : BoundedRegion) {x : ℝ} (hx : x ∈ W.carrier) :
    ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop (𝓝 w) := by
  by_cases hγ : γ.measure = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hconst : exteriorWeightCutoff β (W.exterior γ) x = fun _ => 1 := by
      funext m
      simp [exteriorWeightCutoff, BoundedRegion.exterior, Configuration.restrict,
        Configuration.count, hγ]
    rw [hconst]
    exact tendsto_const_nhds
  · obtain ⟨k, hk⟩ := exists_originWindow_count_pos γ hγ
    obtain ⟨l, hl⟩ := exists_originWindow_containing W
    let j := max k l
    have hkj : (originWindow k).carrier ⊆ (originWindow j).carrier :=
      originWindow_monotone (le_max_left k l)
    have hlj : (originWindow l).carrier ⊆ (originWindow j).carrier :=
      originWindow_monotone (le_max_right k l)
    have hCount : γ.count (originWindow k).carrier ≤ γ.count (originWindow j).carrier := by
      have hmass := measure_mono (μ := γ.measure) hkj
      rw [γ.measure_eq_count (originWindow k).measurable (originWindow k).bounded,
        γ.measure_eq_count (originWindow j).measurable (originWindow j).bounded] at hmass
      exact_mod_cast hmass
    obtain ⟨M, hM⟩ := hMoves j
    exact exists_exteriorWeight_limit_of_containing_isMoveLimit hM (originWindow_zero_mem j)
      (hk.trans_le hCount) W (hl.trans hlj) hx β

theorem ae_all_exteriorWeight_limits_of_canonicalDLR {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ (W : BoundedRegion) (x : ℝ), x ∈ W.carrier →
      ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop (𝓝 w) := by
  have hMoves : ∀ᵐ γ ∂(P : Measure Configuration),
      ∀ k, ∃ M : Configuration → ℝ, IsMoveLimit (originWindow k) γ M := by
    apply eventually_countable_forall.mpr
    intro k
    obtain ⟨A, K, _, hA, _, _, hAdmissible, _⟩ := hP.2 (originWindow k)
    filter_upwards [hA] with γ hγ
    obtain ⟨M, hM, _, _, _⟩ := hAdmissible γ hγ
    exact ⟨M, hM⟩
  filter_upwards [hMoves] with γ hγ W x hx
  exact exists_exteriorWeight_limit_of_origin_moves β γ hγ W hx

/-- Finite logarithmic field, with the same symmetric integer radius as v1. -/
def logExteriorCutoff (η : Configuration) (x : ℝ) (m : ℕ) : ℝ :=
  ∫ u in Icc (-(m : ℝ)) m, Real.log |1 - x / u| ∂η.measure

theorem measurable_logExteriorCutoff (m : ℕ) :
    Measurable (fun p : Configuration × ℝ => logExteriorCutoff p.1 p.2 m) := by
  let κ : Kernel (Configuration × ℝ) ℝ :=
    (restrictedCountKernel (Icc (-(m : ℝ)) m) measurableSet_Icc).comap Prod.fst measurable_fst
  let : IsSFiniteKernel (restrictedCountKernel (Icc (-(m : ℝ)) m) measurableSet_Icc) :=
    restrictedCountKernel_sFinite measurableSet_Icc (Metric.isBounded_Icc _ _)
  let : IsSFiniteKernel κ := by dsimp [κ]; infer_instance
  have hf : Measurable (fun p : (Configuration × ℝ) × ℝ =>
      Real.log |1 - p.1.2 / p.2|) := by fun_prop
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

def logExteriorLimit (η : Configuration) (x : ℝ) : EReal :=
  limsup (fun m : ℕ => (logExteriorCutoff η x m : EReal)) atTop

theorem measurable_logExteriorLimit :
    Measurable (fun p : Configuration × ℝ => logExteriorLimit p.1 p.2) :=
  Measurable.limsup fun m => continuous_coe_real_ereal.measurable.comp
    (measurable_logExteriorCutoff m)

def paperExteriorWeight (β : ℝ) (η : Configuration) (x : ℝ) : ℝ :=
  Real.exp (β * (logExteriorLimit η x).toReal)

theorem measurable_paperExteriorWeight (β : ℝ) :
    Measurable (fun p : Configuration × ℝ => paperExteriorWeight β p.1 p.2) :=
  Real.measurable_exp.comp (measurable_const.mul measurable_logExteriorLimit.ereal_toReal)

theorem paperExteriorWeight_pos (β : ℝ) (η : Configuration) (x : ℝ) :
    0 < paperExteriorWeight β η x := Real.exp_pos _

theorem tendsto_exteriorWeightCutoff_paperExteriorWeight {β : ℝ} (hβ : 0 < β)
    (η : Configuration) (x : ℝ) (hx : η.measure {x} = 0)
    (hw : ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 w)) :
    Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (paperExteriorWeight β η x)) := by
  obtain ⟨w, hw, hLim⟩ := hw
  have hLog : Tendsto (fun m => logExteriorCutoff η x m) atTop (𝓝 (Real.log w / β)) := by
    have h := ((Real.continuousAt_log hw.ne').tendsto.comp hLim).div_const β
    convert h using 1
    funext m
    rw [Function.comp_apply, exteriorWeightCutoff_eq_exp_integral β η x m hx, Real.log_exp]
    exact (mul_div_cancel_left₀ _ hβ.ne').symm
  have hLimit : logExteriorLimit η x = (Real.log w / β : ℝ) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hLog).limsup_eq
  have hWeight : paperExteriorWeight β η x = w := by
    rw [paperExteriorWeight, hLimit, EReal.toReal_coe,
      mul_div_cancel₀ (Real.log w) hβ.ne', Real.exp_log hw]
  rw [hWeight]
  exact hLim

/-- A single jointly Borel positive version realizes the actual raw products. -/
theorem ae_paperExteriorWeight_limits_of_canonicalDLR {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ (W : BoundedRegion) (x : ℝ), x ∈ W.carrier →
      Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop
        (𝓝 (paperExteriorWeight β (W.exterior γ) x)) := by
  filter_upwards [ae_all_exteriorWeight_limits_of_canonicalDLR hP] with γ hγ W x hx
  have hAtom : (W.exterior γ).measure {x} = 0 := by
    change γ.measure.restrict W.carrierᶜ {x} = 0
    rw [Measure.restrict_apply (measurableSet_singleton x),
      Set.singleton_inter_of_notMem (by simpa using hx), measure_empty]
  exact tendsto_exteriorWeightCutoff_paperExteriorWeight hP.1 (W.exterior γ) x hAtom (hγ W x hx)

theorem sineBetaLaw_ae_paperExteriorWeight_limits (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
      ∀ (W : BoundedRegion) (x : ℝ), x ∈ W.carrier →
        0 < paperExteriorWeight β (W.exterior γ) x ∧
          Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop
            (𝓝 (paperExteriorWeight β (W.exterior γ) x)) := by
  filter_upwards [ae_paperExteriorWeight_limits_of_canonicalDLR
    (sineBetaLaw_canonicalDLR β hβ)] with γ hγ W x hx
  exact ⟨paperExteriorWeight_pos _ _ _, hγ W x hx⟩

/-- The factor one-half in the canonical ordered interaction gives exactly one
copy of each unordered pair in the paper density. -/
theorem interiorHamiltonian_ofTuple_eq_sum {n : ℕ} (Λ : Window)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x) :
    (interiorHamiltonian Λ (Configuration.ofTuple x)).toReal =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then logKernel (x i - x j) else 0 := by
  have hSimple := ofTuple_simple_of_injective x hinj
  rw [interiorHamiltonian, ite_eq_left hSimple, EReal.toReal_coe,
    Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre x hx).1]
  simp_rw [Configuration.integral_ofTuple]
  have hPoint (i j : Fin n) : logKernel (x i - x j) =
      (if i < j then logKernel (x i - x j) else 0) +
      (if j < i then logKernel (x j - x i) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [logKernel]
    · simp [h, not_lt.mpr h.le, logKernel, abs_sub_comm]
  have hSplit : (∑ i : Fin n, ∑ j : Fin n, logKernel (x i - x j)) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then logKernel (x i - x j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then logKernel (x j - x i) else 0) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then logKernel (x i - x j) else 0) +
            (if j < i then logKernel (x j - x i) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hPoint i j)
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hSwap : (∑ i : Fin n, ∑ j : Fin n, if j < i then logKernel (x j - x i) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then logKernel (x i - x j) else 0 :=
    Finset.sum_comm
  rw [hSplit, hSwap]
  ring

theorem exp_neg_interiorHamiltonian_eq_vandermonde (β : ℝ) {n : ℕ} (Λ : Window)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x) :
    Real.exp (-β * (interiorHamiltonian Λ (Configuration.ofTuple x)).toReal) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ β else 1 := by
  rw [interiorHamiltonian_ofTuple_eq_sum Λ x hx hinj, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij.ne)))]
    simp [logKernel]
    ring
  · simp [hij]

theorem gibbsWeight_ofTuple_eq_labelled_of_log_energy (β : ℝ) {n : ℕ} (Λ : Window)
    (M : Configuration → ℝ) (l : ℝ → ℝ) (c : ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x)
    (hM : M (Configuration.ofTuple x) = c - ∑ i, l (x i)) :
    gibbsWeight β Λ M (Configuration.ofTuple x) =
      ENNReal.ofReal (Real.exp (-β * c)) *
        labelledGibbsWeight β (fun u => Real.exp (β * l u)) x := by
  have hSimple := ofTuple_simple_of_injective x hinj
  have hFin : interiorHamiltonian Λ (Configuration.ofTuple x) ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hSimple]
    exact EReal.coe_ne_top _
  rw [gibbsWeight, ite_eq_right hFin, hM]
  have hExp : Real.exp (-β * ((interiorHamiltonian Λ (Configuration.ofTuple x)).toReal +
      (c - ∑ i, l (x i)))) =
      Real.exp (-β * c) *
        ((∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ β else 1) *
          ∏ i : Fin n, Real.exp (β * l (x i))) := by
    rw [← exp_neg_interiorHamiltonian_eq_vandermonde β Λ x hx hinj,
      ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hExp, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

theorem ae_labelledInteriorVolume_mem_injective (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (n : ℕ) :
    ∀ᵐ x ∂labelledInteriorVolume W n, (∀ i, x i ∈ W.carrier) ∧ Function.Injective x := by
  let : IsProbabilityMeasure (SineBetaDLR.uniformOn W.carrier) := uniformOn_probability (W.toWindow hW)
  have h := (ae_independentCoordinates_mem (W.toWindow hW) n).and
    (ae_independentCoordinates_injective n (SineBetaDLR.uniformOn W.carrier))
  change ∀ᵐ x ∂independentCoordinates n (SineBetaDLR.uniformOn W.carrier),
    (∀ i, x i ∈ W.carrier) ∧ Function.Injective x at h
  rw [independentCoordinates_uniformOn_eq W hW n] at h
  exact (Measure.ae_ennreal_smul_measure_iff (pow_ne_zero n
    (ENNReal.inv_ne_zero.mpr W.bounded.measure_lt_top.ne))).mp h

theorem canonicalGibbs_eq_labelled_of_log_energy (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (γ : Configuration) (M : Configuration → ℝ)
    (hg : Measurable (gibbsWeight β (W.toWindow hW) M)) (l : ℝ → ℝ) (c : ℝ)
    (hEnergy : ∀ x : Fin (γ.count W.carrier) → ℝ, (∀ i, x i ∈ W.carrier) →
      M (Configuration.ofTuple x) = c - ∑ i, l (x i)) :
    canonicalGibbs β (W.toWindow hW) γ M =
      ((gibbsPartition β W (γ.count W.carrier) (fun u => Real.exp (β * l u)))⁻¹ •
        (labelledInteriorVolume W (γ.count W.carrier)).withDensity
          (labelledGibbsWeight β (fun u => Real.exp (β * l u)))).map Configuration.ofTuple := by
  apply canonicalGibbs_eq_labelled_of_density β W hW γ M hg _
    (ENNReal.ofReal (Real.exp (-β * c)))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  filter_upwards [ae_labelledInteriorVolume_mem_injective W hW (γ.count W.carrier)] with x hx
  exact gibbsWeight_ofTuple_eq_labelled_of_log_energy β (W.toWindow hW) M l c x hx.1 hx.2
    (hEnergy x hx.1)

theorem cutoff_two_mul (m : ℕ) : cutoff (2 * m) = Icc (-(m : ℝ)) m := by
  simp only [cutoff, Nat.cast_mul, Nat.cast_ofNat]
  congr 1 <;> ring

theorem logExteriorCutoff_eq_neg_logKernel_integral (η : Configuration) (x : ℝ) (m : ℕ)
    (hx : η.measure {x} = 0) (h0 : η.measure {0} = 0) :
    logExteriorCutoff η x m =
      -((∫ u in Icc (-(m : ℝ)) m, logKernel (x - u) ∂η.measure) -
        ∫ u in Icc (-(m : ℝ)) m, logKernel u ∂η.measure) := by
  have h := Real.exp_injective ((exteriorWeightCutoff_eq_exp_integral 1 η x m hx).symm.trans
    (exteriorWeightCutoff_eq_exp_logKernel 1 η x m hx h0))
  simp only [one_mul, neg_one_mul] at h
  rw [integral_sub (η.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _)
    (η.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _)] at h
  exact h

theorem truncatedMove_sub_eq_logExteriorCutoff (Λ : Window) (γ : Configuration)
    (h0 : (γ.restrict Λ.carrierᶜ Λ.measurable.compl).measure {0} = 0)
    {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hy : ∀ i, y i ∈ Λ.carrier)
    (m : ℕ) :
    truncatedMove Λ (2 * m) (Configuration.ofTuple x) γ -
      truncatedMove Λ (2 * m) (Configuration.ofTuple y) γ =
      -(∑ i, logExteriorCutoff (γ.restrict Λ.carrierᶜ Λ.measurable.compl) (x i) m) +
        ∑ i, logExteriorCutoff (γ.restrict Λ.carrierᶜ Λ.measurable.compl) (y i) m := by
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  have hAtom (a : ℝ) (ha : a ∈ Λ.carrier) : ξ.measure {a} = 0 := by
    change γ.measure.restrict Λ.carrierᶜ {a} = 0
    rw [Measure.restrict_apply (measurableSet_singleton a),
      Set.singleton_inter_of_notMem (by simpa using ha), measure_empty]
  have hExt : γ.measure.restrict (cutoff (2 * m) \ Λ.carrier) =
      ξ.measure.restrict (Icc (-(m : ℝ)) m) := by
    change _ = (γ.measure.restrict Λ.carrierᶜ).restrict _
    rw [Measure.restrict_restrict measurableSet_Icc, cutoff_two_mul]
    congr 1
  have hLog (a : ℝ) (ha : a ∈ Λ.carrier) :=
    logExteriorCutoff_eq_neg_logKernel_integral ξ a m (hAtom a ha) h0
  rw [truncatedMove, truncatedMove,
    Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre x hx).1,
    Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre y hy).1, hExt]
  simp_rw [Configuration.integral_ofTuple]
  have hXsum : (∑ i, logExteriorCutoff ξ (x i) m) =
      ∑ i, -((∫ u in Icc (-(m : ℝ)) m, logKernel (x i - u) ∂ξ.measure) -
        ∫ u in Icc (-(m : ℝ)) m, logKernel u ∂ξ.measure) :=
    Finset.sum_congr rfl (fun i _ => hLog (x i) (hx i))
  have hYsum : (∑ i, logExteriorCutoff ξ (y i) m) =
      ∑ i, -((∫ u in Icc (-(m : ℝ)) m, logKernel (y i - u) ∂ξ.measure) -
        ∫ u in Icc (-(m : ℝ)) m, logKernel u ∂ξ.measure) :=
    Finset.sum_congr rfl (fun i _ => hLog (y i) (hy i))
  change _ = -(∑ i, logExteriorCutoff ξ (x i) m) + ∑ i, logExteriorCutoff ξ (y i) m
  rw [hXsum, hYsum]
  simp_rw [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem tendsto_logExteriorCutoff_logExteriorLimit {β : ℝ} (hβ : 0 < β)
    (η : Configuration) (x : ℝ) (hx : η.measure {x} = 0)
    (hw : ∃ w : ℝ, 0 < w ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 w)) :
    Tendsto (logExteriorCutoff η x) atTop (𝓝 (logExteriorLimit η x).toReal) := by
  obtain ⟨w, hw, hLim⟩ := hw
  have hLog : Tendsto (fun m => logExteriorCutoff η x m) atTop (𝓝 (Real.log w / β)) := by
    have h := ((Real.continuousAt_log hw.ne').tendsto.comp hLim).div_const β
    convert h using 1
    funext m
    rw [Function.comp_apply, exteriorWeightCutoff_eq_exp_integral β η x m hx, Real.log_exp]
    exact (mul_div_cancel_left₀ _ hβ.ne').symm
  have hLimit : logExteriorLimit η x = (Real.log w / β : ℝ) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hLog).limsup_eq
  rw [hLimit, EReal.toReal_coe]
  exact hLog

theorem moveLimit_log_energy_of_logExteriorCutoff_limits
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit Λ γ M)
    (h0 : (γ.restrict Λ.carrierᶜ Λ.measurable.compl).measure {0} = 0)
    (l : ℝ → ℝ)
    (hLogs : ∀ a ∈ Λ.carrier, Tendsto
      (logExteriorCutoff (γ.restrict Λ.carrierᶜ Λ.measurable.compl) a) atTop (𝓝 (l a))) :
    ∃ c : ℝ, ∀ x : Fin (γ.count Λ.carrier) → ℝ, (∀ i, x i ∈ Λ.carrier) →
      M (Configuration.ofTuple x) = c - ∑ i, l (x i) := by
  obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero Λ.volume_pos.ne'
  let n := γ.count Λ.carrier
  let y : Fin n → ℝ := fun _ => a
  let c := M (Configuration.ofTuple y) + ∑ i, l (y i)
  refine ⟨c, fun x hx => ?_⟩
  have hMove (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Λ.carrier) :
      Tendsto (fun p => truncatedMove Λ p (Configuration.ofTuple z) γ)
        atTop (𝓝 (M (Configuration.ofTuple z))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hM ε hε] with p hp
    simpa only [Real.dist_eq] using hp.2.2 _ (ofTuple_mem_fibre z hz)
  have hScale : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k, fun m hm => by omega⟩
  have hL := ((hMove x hx).sub (hMove y (fun _ => ha))).comp hScale
  have hX := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    hLogs (x i) (hx i))
  have hY := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    hLogs (y i) ha)
  have hR := hX.neg.add hY
  have hEq : M (Configuration.ofTuple x) - M (Configuration.ofTuple y) =
      -(∑ i, l (x i)) + ∑ i, l (y i) := by
    apply tendsto_nhds_unique hL
    exact hR.congr (fun m => (truncatedMove_sub_eq_logExteriorCutoff Λ γ h0 x y hx (fun _ => ha) m).symm)
  dsimp [c]
  linarith

theorem partition_eq_labelled_of_density (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (γ : Configuration) (M : Configuration → ℝ)
    (hg : Measurable (gibbsWeight β (W.toWindow hW) M)) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) (hcTop : c ≠ ⊤)
    (hDensity : (gibbsWeight β (W.toWindow hW) M ∘ Configuration.ofTuple)
      =ᵐ[labelledInteriorVolume W (γ.count W.carrier)] c • labelledGibbsWeight β ω) :
    partition β (W.toWindow hW) γ M =
      (((volume W.carrier)⁻¹ ^ γ.count W.carrier) * c) *
        gibbsPartition β W (γ.count W.carrier) ω := by
  have hRaw := binomial_withDensity_eq_labelled W hW (γ.count W.carrier)
    (gibbsWeight β (W.toWindow hW) M) hg (labelledGibbsWeight β ω) c hcTop hDensity
  have h := congrArg (fun ν : Measure Configuration => ν univ) hRaw
  simpa only [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (Configuration.measurable_ofTuple _) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    partition, gibbsPartition, BoundedRegion.toWindow] using h

theorem labelled_partition_pos_lt_top_of_density (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (γ : Configuration) (M : Configuration → ℝ)
    (hg : Measurable (gibbsWeight β (W.toWindow hW) M)) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤)
    (hDensity : (gibbsWeight β (W.toWindow hW) M ∘ Configuration.ofTuple)
      =ᵐ[labelledInteriorVolume W (γ.count W.carrier)] c • labelledGibbsWeight β ω)
    (hZ₀ : 0 < partition β (W.toWindow hW) γ M)
    (hZTop : partition β (W.toWindow hW) γ M < ⊤) :
    0 < gibbsPartition β W (γ.count W.carrier) ω ∧
      gibbsPartition β W (γ.count W.carrier) ω < ⊤ := by
  have hPart := partition_eq_labelled_of_density β W hW γ M hg ω c hcTop hDensity
  have hd₀ : ((volume W.carrier)⁻¹ ^ γ.count W.carrier) * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr W.bounded.measure_lt_top.ne)) hc₀
  constructor
  · by_contra! hZ
    have hz : gibbsPartition β W (γ.count W.carrier) ω = 0 := le_antisymm hZ bot_le
    rw [hPart, hz, mul_zero] at hZ₀
    exact lt_irrefl _ hZ₀
  · by_contra! hZ
    have hz : gibbsPartition β W (γ.count W.carrier) ω = ⊤ := top_le_iff.mp hZ
    rw [hPart, hz, ENNReal.mul_top hd₀] at hZTop
    exact lt_irrefl _ hZTop

theorem canonicalGibbs_eq_paperExteriorWeight_of_isMoveLimit {β : ℝ} (hβ : 0 < β)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (γ : Configuration)
    {M : Configuration → ℝ} (hM : IsMoveLimit (W.toWindow hW) γ M)
    (hZ₀ : 0 < partition β (W.toWindow hW) γ M)
    (hZTop : partition β (W.toWindow hW) γ M < ⊤)
    (h0 : (W.exterior γ).measure {0} = 0)
    (hLimits : ∀ x ∈ W.carrier, ∃ w : ℝ, 0 < w ∧
      Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop (𝓝 w)) :
    canonicalGibbs β (W.toWindow hW) γ M =
      ((gibbsPartition β W (γ.count W.carrier) (paperExteriorWeight β (W.exterior γ)))⁻¹ •
        (labelledInteriorVolume W (γ.count W.carrier)).withDensity
          (labelledGibbsWeight β (paperExteriorWeight β (W.exterior γ)))).map Configuration.ofTuple ∧
    0 < gibbsPartition β W (γ.count W.carrier) (paperExteriorWeight β (W.exterior γ)) ∧
      gibbsPartition β W (γ.count W.carrier) (paperExteriorWeight β (W.exterior γ)) < ⊤ := by
  let Λ := W.toWindow hW
  let ξ := W.exterior γ
  let n := γ.count W.carrier
  let l := fun x => (logExteriorLimit ξ x).toReal
  have hLogs : ∀ a ∈ Λ.carrier, Tendsto (logExteriorCutoff ξ a) atTop (𝓝 (l a)) := by
    intro a ha
    change a ∈ W.carrier at ha
    have hAtom : ξ.measure {a} = 0 := by
      change γ.measure.restrict W.carrierᶜ {a} = 0
      rw [Measure.restrict_apply (measurableSet_singleton a),
        Set.singleton_inter_of_notMem (by simpa using ha), measure_empty]
    exact tendsto_logExteriorCutoff_logExteriorLimit hβ ξ a hAtom (hLimits a ha)
  obtain ⟨c, hc⟩ := moveLimit_log_energy_of_logExteriorCutoff_limits hM h0 l hLogs
  obtain ⟨r, hr⟩ := exists_simple_fibre_reference Λ
  let G := fun η => (exteriorPotential Λ r (fun _ => n) ξ η).toReal
  have hG (η : Configuration) (hη : η ∈ Configuration.fibre W.carrier n) :
      G η = M η - M (r n) := by
    have hEq := hM.exteriorPotential_eq (n := fun _ => n)
      (fun j => (hr j).1) (by rfl) hη
    simpa only [G, Λ, ξ, n, BoundedRegion.exterior, BoundedRegion.toWindow, EReal.toReal_coe] using congrArg EReal.toReal hEq
  have hg : Measurable (gibbsWeight β Λ G) :=
    (measurable_exteriorWeight β Λ r (n := fun _ => n) measurable_const).comp measurable_prodMk_left
  have hEnergy : ∀ x : Fin n → ℝ, (∀ i, x i ∈ W.carrier) →
      G (Configuration.ofTuple x) = (c - M (r n)) - ∑ i, l (x i) := by
    intro x hx
    have hc' : M (Configuration.ofTuple x) = c - ∑ i, l (x i) := hc x hx
    rw [hG _ (ofTuple_mem_fibre x hx), hc']
    ring
  have hGauge := canonicalGibbs_gauge β Λ γ M G (-M (r n))
    (fun η hη => by rw [hG η hη]; ring)
  have hDensity : (gibbsWeight β Λ G ∘ Configuration.ofTuple) =ᵐ[labelledInteriorVolume W n]
      ENNReal.ofReal (Real.exp (-β * (c - M (r n)))) •
        labelledGibbsWeight β (paperExteriorWeight β ξ) := by
    filter_upwards [ae_labelledInteriorVolume_mem_injective W hW n] with x hx
    exact gibbsWeight_ofTuple_eq_labelled_of_log_energy β Λ G l (c - M (r n)) x hx.1 hx.2
      (hEnergy x hx.1)
  have hGZ₀ : 0 < partition β Λ γ G := by
    rw [hGauge.2]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hZ₀.ne'
  have hGZTop : partition β Λ γ G < ⊤ := by
    rw [hGauge.2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZTop
  refine ⟨?_, ?_⟩
  · rw [← hGauge.1]
    exact canonicalGibbs_eq_labelled_of_density β W hW γ G hg _ _
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hDensity
  · exact labelled_partition_pos_lt_top_of_density β W hW γ G hg _ _
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hDensity hGZ₀ hGZTop

theorem measurable_labelledGibbsWeight (β : ℝ) (n : ℕ)
    (ω : Configuration → ℝ → ℝ) (hω : Measurable (Function.uncurry ω)) :
    Measurable (fun p : Configuration × (Fin n → ℝ) => labelledGibbsWeight β (ω p.1) p.2) := by
  have hωi (i : Fin n) : Measurable (fun p : Configuration × (Fin n → ℝ) => ω p.1 (p.2 i)) :=
    hω.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  unfold labelledGibbsWeight
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.mul
  · fun_prop
  · exact Finset.measurable_prod Finset.univ (fun i _ => hωi i)

theorem measurable_gibbsPartition (β : ℝ) (W : BoundedRegion) (n : ℕ)
    (ω : Configuration → ℝ → ℝ) (hω : Measurable (Function.uncurry ω)) :
    Measurable (fun ξ => gibbsPartition β W n (ω ξ)) := by
  let : SigmaFinite (labelledInteriorVolume W n) := by unfold labelledInteriorVolume; infer_instance
  exact Measurable.lintegral_kernel_prod_right
    (κ := Kernel.const Configuration (labelledInteriorVolume W n))
    (measurable_labelledGibbsWeight β n ω hω)

theorem measurable_goodExteriorLaw (β : ℝ) (W : BoundedRegion) (n : ℕ)
    (ω : Configuration → ℝ → ℝ) (hω : Measurable (Function.uncurry ω)) :
    Measurable (fun ξ => goodExteriorLaw β W ξ n (ω ξ)) := by
  let : SigmaFinite (labelledInteriorVolume W n) := by unfold labelledInteriorVolume; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let T : Set (Configuration × (Fin n → ℝ)) := {p | p.1.add (Configuration.ofTuple p.2) ∈ B}
  have hT : MeasurableSet T := hB.preimage (Configuration.measurable_add.comp
    (measurable_fst.prodMk ((Configuration.measurable_ofTuple n).comp measurable_snd)))
  have hIntegral : Measurable (fun ξ => ∫⁻ x,
      T.indicator (fun p : Configuration × (Fin n → ℝ) =>
        labelledGibbsWeight β (ω p.1) p.2) (ξ, x) ∂labelledInteriorVolume W n) :=
    Measurable.lintegral_kernel_prod_right
      (κ := Kernel.const Configuration (labelledInteriorVolume W n))
      ((measurable_labelledGibbsWeight β n ω hω).indicator hT)
  have hEval (ξ : Configuration) : goodExteriorLaw β W ξ n (ω ξ) B =
      (gibbsPartition β W n (ω ξ))⁻¹ * ∫⁻ x,
        T.indicator (fun p : Configuration × (Fin n → ℝ) =>
          labelledGibbsWeight β (ω p.1) p.2) (ξ, x) ∂labelledInteriorVolume W n := by
    have hGlue : Measurable (fun x : Fin n → ℝ => ξ.add (Configuration.ofTuple x)) :=
      Configuration.measurable_add.comp (measurable_const.prodMk (Configuration.measurable_ofTuple n))
    rw [goodExteriorLaw, Measure.map_apply hGlue hB, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ (hB.preimage hGlue), ← lintegral_indicator (hB.preimage hGlue)]
    rfl
  simp_rw [hEval]
  exact (measurable_gibbsPartition β W n ω hω).inv.mul hIntegral

theorem measurable_goodExteriorLaw_variable (β : ℝ) (W : BoundedRegion)
    (N : Configuration → ℕ) (hN : Measurable N)
    (ω : Configuration → ℝ → ℝ) (hω : Measurable (Function.uncurry ω)) :
    Measurable (fun ξ => goodExteriorLaw β W ξ (N ξ) (ω ξ)) := by
  have h : Measurable (fun p : ℕ × Configuration => goodExteriorLaw β W p.2 p.1 (ω p.2)) :=
    measurable_from_prod_countable_right (fun n => measurable_goodExteriorLaw β W n ω hω)
  exact h.comp (hN.prodMk measurable_id)

def repeatedReference (a : ℝ) (n : ℕ) : Configuration := Configuration.ofTuple (fun _ : Fin n => a)

theorem repeatedReference_mem_fibre (W : BoundedRegion) (a : ℝ) (ha : a ∈ W.carrier) (n : ℕ) :
    repeatedReference a n ∈ Configuration.fibre W.carrier n := ofTuple_mem_fibre _ (fun _ => ha)

def glueKernel (K : Kernel Configuration Configuration) : Kernel Configuration Configuration :=
  (Kernel.prod Kernel.id K).map (fun p => p.1.add p.2)

instance glueKernel_markov (K : Kernel Configuration Configuration) [IsMarkovKernel K] :
    IsMarkovKernel (glueKernel K) := by
  unfold glueKernel
  exact Kernel.IsMarkovKernel.map _ Configuration.measurable_add

theorem glueKernel_apply (K : Kernel Configuration Configuration) [IsMarkovKernel K] (ξ : Configuration) :
    glueKernel K ξ = (K ξ).map (fun η => ξ.add η) := by
  ext B hB
  rw [glueKernel, Kernel.map_apply _ Configuration.measurable_add,
    Measure.map_apply Configuration.measurable_add hB,
    Kernel.id_prod_apply' K ξ (hB.preimage Configuration.measurable_add),
    Measure.map_apply (show Measurable (fun η : Configuration => ξ.add η) from
      Configuration.measurable_add.comp (measurable_const.prodMk measurable_id)) hB]
  rfl

def paperReferenceScalar (β a : ℝ) (N : Configuration → ℕ) (ξ : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * ((N ξ : ℝ) * (logExteriorLimit ξ a).toReal)))

theorem paperReferenceScalar_pos (β a : ℝ) (N : Configuration → ℕ) (ξ : Configuration) :
    0 < paperReferenceScalar β a N ξ := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem paperReferenceScalar_ne_top (β a : ℝ) (N : Configuration → ℕ) (ξ : Configuration) :
    paperReferenceScalar β a N ξ ≠ ⊤ := ENNReal.ofReal_ne_top

theorem measurable_paperReferenceScalar (β a : ℝ) {N : Configuration → ℕ} (hN : Measurable N) :
    Measurable (paperReferenceScalar β a N) := by
  have hL : Measurable (fun ξ => (logExteriorLimit ξ a).toReal) :=
    (measurable_logExteriorLimit.comp (measurable_id.prodMk measurable_const)).ereal_toReal
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hN).mul hL)))

def exteriorLogGoodSet (W : BoundedRegion) : Set Configuration :=
  {ξ | ∀ᵐ x ∂(volume.restrict W.carrier), Tendsto (logExteriorCutoff ξ x) atTop
    (𝓝 (logExteriorLimit ξ x).toReal)}

theorem measurableSet_exteriorLogGoodSet (W : BoundedRegion) : MeasurableSet (exteriorLogGoodSet W) := by
  let T : Set (Configuration × ℝ) := {p | Tendsto (logExteriorCutoff p.1 p.2) atTop
    (𝓝 (logExteriorLimit p.1 p.2).toReal)}
  have hT : MeasurableSet T := measurableSet_tendsto_fun
    (fun m => measurable_logExteriorCutoff m) measurable_logExteriorLimit.ereal_toReal
  have hSections := (Kernel.const Configuration (volume.restrict W.carrier)).measurable_kernel_prodMk_left hT.compl
  change MeasurableSet {ξ | ∀ᵐ x ∂(volume.restrict W.carrier), (ξ, x) ∈ T}
  simp only [ae_iff]
  exact measurableSet_eq_fun hSections measurable_const

def exteriorDensityGoodSector (β : ℝ) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a : ℝ) (N : Configuration → ℕ) (n : ℕ) : Set Configuration :=
  {ξ | ∀ᵐ x ∂labelledInteriorVolume W n,
    exteriorWeight β (W.toWindow hW) (repeatedReference a) N ξ (Configuration.ofTuple x) =
      paperReferenceScalar β a N ξ * labelledGibbsWeight β (paperExteriorWeight β ξ) x}

theorem measurableSet_exteriorDensityGoodSector (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (a : ℝ) {N : Configuration → ℕ} (hN : Measurable N) (n : ℕ) :
    MeasurableSet (exteriorDensityGoodSector β W hW a N n) := by
  let : SigmaFinite (labelledInteriorVolume W n) := by unfold labelledInteriorVolume; infer_instance
  let T : Set (Configuration × (Fin n → ℝ)) := {p |
    exteriorWeight β (W.toWindow hW) (repeatedReference a) N p.1 (Configuration.ofTuple p.2) =
      paperReferenceScalar β a N p.1 * labelledGibbsWeight β (paperExteriorWeight β p.1) p.2}
  have hLeft : Measurable (fun p : Configuration × (Fin n → ℝ) =>
    exteriorWeight β (W.toWindow hW) (repeatedReference a) N p.1 (Configuration.ofTuple p.2)) :=
    (measurable_exteriorWeight β (W.toWindow hW) (repeatedReference a) hN).comp
      (measurable_fst.prodMk ((Configuration.measurable_ofTuple n).comp measurable_snd))
  have hRight : Measurable (fun p : Configuration × (Fin n → ℝ) =>
      paperReferenceScalar β a N p.1 * labelledGibbsWeight β (paperExteriorWeight β p.1) p.2) :=
    ((measurable_paperReferenceScalar β a hN).comp measurable_fst).mul
      (measurable_labelledGibbsWeight β n (paperExteriorWeight β) (measurable_paperExteriorWeight β))
  have hT : MeasurableSet T := measurableSet_eq_fun hLeft hRight
  have hSections := (Kernel.const Configuration (labelledInteriorVolume W n)).measurable_kernel_prodMk_left hT.compl
  change MeasurableSet {ξ | ∀ᵐ x ∂labelledInteriorVolume W n, (ξ, x) ∈ T}
  simp only [ae_iff]
  exact measurableSet_eq_fun hSections measurable_const

def exteriorProductGoodSet (β : ℝ) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a : ℝ) (N : Configuration → ℕ) : Set Configuration :=
  Configuration.Inside W.carrierᶜ ∩ {ξ | ξ.measure {0} = 0} ∩ exteriorLogGoodSet W ∩
    {ξ | 0 < exteriorPartition β (W.toWindow hW) (repeatedReference a) N ξ ∧
      exteriorPartition β (W.toWindow hW) (repeatedReference a) N ξ < ⊤} ∩
    ⋃ n, {ξ | N ξ = n} ∩ exteriorDensityGoodSector β W hW a N n

theorem measurableSet_exteriorProductGoodSet (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (a : ℝ) {N : Configuration → ℕ} (hN : Measurable N) :
    MeasurableSet (exteriorProductGoodSet β W hW a N) := by
  have hZ := measurable_exteriorPartition β (W.toWindow hW) (repeatedReference a) hN
  exact ((((Configuration.measurableSet_inside W.measurable.compl).inter
    (measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton 0)) measurable_const)).inter
    (measurableSet_exteriorLogGoodSet W)).inter
    ((measurableSet_lt measurable_const hZ).inter (measurableSet_lt hZ measurable_const))).inter
    (MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun hN measurable_const).inter
        (measurableSet_exteriorDensityGoodSector β W hW a hN n))

theorem exteriorProductGoodSet_formula (β : ℝ) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a : ℝ) (ha : a ∈ W.carrier) {N : Configuration → ℕ} (hN : Measurable N)
    (ξ : Configuration) (hξ : ξ ∈ exteriorProductGoodSet β W hW a N) :
    glueKernel (exteriorGibbsKernel β (W.toWindow hW) (repeatedReference a) hN) ξ =
      goodExteriorLaw β W ξ (N ξ) (paperExteriorWeight β ξ) ∧
    0 < gibbsPartition β W (N ξ) (paperExteriorWeight β ξ) ∧
      gibbsPartition β W (N ξ) (paperExteriorWeight β ξ) < ⊤ := by
  rcases hξ with ⟨⟨⟨⟨_, _⟩, _⟩, hZ⟩, hD⟩
  obtain ⟨n, hNn, hD⟩ := mem_iUnion.mp hD
  let Λ := W.toWindow hW
  let r := repeatedReference a
  let γ := r n
  let G := fun η => (exteriorPotential Λ r N ξ η).toReal
  change N ξ = n at hNn
  change 0 < exteriorPartition β Λ r N ξ ∧ exteriorPartition β Λ r N ξ < ⊤ at hZ
  have hRefCount : γ.count W.carrier = n := by
    have hm := (repeatedReference_mem_fibre W a ha n).2
    rw [γ.measure_eq_count W.measurable W.bounded] at hm
    exact_mod_cast hm
  have hg : Measurable (gibbsWeight β Λ G) :=
    (measurable_exteriorWeight β Λ r hN).comp measurable_prodMk_left
  have hPart : partition β Λ γ G = exteriorPartition β Λ r N ξ := by
    unfold partition exteriorPartition
    change (∫⁻ η, gibbsWeight β Λ G η ∂binomial Λ (γ.count W.carrier)) = _
    rw [hRefCount, hNn]
    rfl
  have hNorm : canonicalGibbs β Λ γ G = exteriorGibbsMeasure β Λ r N ξ := by
    unfold exteriorGibbsMeasure
    dsimp only
    rw [ite_eq_left hZ]
    unfold canonicalGibbs
    rw [hPart]
    change _ • (binomial Λ (γ.count W.carrier)).withDensity _ = _
    rw [hRefCount, hNn]
    rfl
  have hDensity : (gibbsWeight β Λ G ∘ Configuration.ofTuple) =ᵐ[
      labelledInteriorVolume W (γ.count W.carrier)]
      paperReferenceScalar β a N ξ • labelledGibbsWeight β (paperExteriorWeight β ξ) := by
    rw [hRefCount]
    exact hD
  have hGlue := canonicalGibbs_glue_eq_goodExteriorLaw_of_density β W hW γ ξ G hg
    (paperExteriorWeight β ξ) (paperReferenceScalar β a N ξ)
    (paperReferenceScalar_pos β a N ξ).ne' (paperReferenceScalar_ne_top β a N ξ) hDensity
  have hLabelZ := labelled_partition_pos_lt_top_of_density β W hW γ G hg
    (paperExteriorWeight β ξ) (paperReferenceScalar β a N ξ)
    (paperReferenceScalar_pos β a N ξ).ne' (paperReferenceScalar_ne_top β a N ξ) hDensity
    (by rw [hPart]; exact hZ.1) (by rw [hPart]; exact hZ.2)
  refine ⟨?_, ?_⟩
  · rw [glueKernel_apply]
    change (exteriorGibbsMeasure β Λ r N ξ).map (fun η => ξ.add η) = _
    rw [← hNorm, hGlue, hRefCount, ← hNn]
  · simpa only [hRefCount, ← hNn] using hLabelZ

theorem exteriorLogGoodSet_raw_limits (β : ℝ) (W : BoundedRegion) (ξ : Configuration)
    (hInside : ξ ∈ Configuration.Inside W.carrierᶜ) (hLog : ξ ∈ exteriorLogGoodSet W) :
    ∀ᵐ x ∂(volume.restrict W.carrier),
      0 < paperExteriorWeight β ξ x ∧
        Tendsto (exteriorWeightCutoff β ξ x) atTop (𝓝 (paperExteriorWeight β ξ x)) := by
  filter_upwards [hLog, ae_restrict_mem W.measurable] with x hx hxW
  have hW0 : ξ.measure W.carrier = 0 := by simpa [Configuration.Inside] using hInside
  have hAtom : ξ.measure {x} = 0 := le_antisymm
    ((measure_mono (singleton_subset_iff.mpr hxW)).trans_eq hW0) bot_le
  refine ⟨paperExteriorWeight_pos _ _ _, ?_⟩
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hx.const_mul β)
  exact hExp.congr (fun m => (exteriorWeightCutoff_eq_exp_integral β ξ x m hAtom).symm)

def productExteriorKernel (β : ℝ) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a : ℝ) {N : Configuration → ℕ} (hN : Measurable N) : Kernel Configuration Configuration :=
  Kernel.piecewise (measurableSet_exteriorProductGoodSet β W hW a hN)
    (glueKernel (exteriorGibbsKernel β (W.toWindow hW) (repeatedReference a) hN)) Kernel.id

instance productExteriorKernel_markov (β : ℝ) (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a : ℝ) {N : Configuration → ℕ} (hN : Measurable N) :
    IsMarkovKernel (productExteriorKernel β W hW a hN) := by
  unfold productExteriorKernel
  infer_instance

set_option maxHeartbeats 800000 in
theorem isExteriorGibbsKernel_productExteriorKernel {β : ℝ} {P : PointProcess}
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (a : ℝ) (ha : a ∈ W.carrier)
    {N : Configuration → ℕ} (hN : Measurable N)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration), γ.count W.carrier = N (W.exterior γ))
    (hGood : ∀ᵐ γ ∂(P : Measure Configuration), W.exterior γ ∈ exteriorProductGoodSet β W hW a N) :
    IsExteriorGibbsKernel β P W (productExteriorKernel β W hW a hN) := by
  refine ⟨inferInstance, N, exteriorProductGoodSet β W hW a N, paperExteriorWeight β,
    hN, measurableSet_exteriorProductGoodSet β W hW a hN, hCount, hGood, ?_, ?_⟩
  · intro ξ hξ
    have hFormula := exteriorProductGoodSet_formula β W hW a ha hN ξ hξ
    have hMem := hξ
    rcases hξ with ⟨⟨⟨⟨hInside, h0⟩, hLog⟩, _⟩, _⟩
    have hω : Measurable (paperExteriorWeight β ξ) :=
      Measurable.of_uncurry_left (f := paperExteriorWeight β) (measurable_paperExteriorWeight β)
    refine ⟨hInside, h0, hω,
      exteriorLogGoodSet_raw_limits β W ξ hInside hLog, hFormula.2.1, hFormula.2.2, ?_⟩
    rw [productExteriorKernel, Kernel.piecewise_apply, ite_eq_left hMem]
    exact hFormula.1
  · intro ξ hξ
    rw [productExteriorKernel, Kernel.piecewise_apply, ite_eq_right hξ]
    rfl

set_option maxHeartbeats 800000 in
theorem exteriorProductGoodSet_of_isMoveLimit {β : ℝ} (hβ : 0 < β)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (a : ℝ) (ha : a ∈ W.carrier)
    {N : Configuration → ℕ} (_hN : Measurable N) (γ : Configuration)
    (hCount : N (W.exterior γ) = γ.count W.carrier)
    {M : Configuration → ℝ} (hM : IsMoveLimit (W.toWindow hW) γ M)
    (hZ₀ : 0 < partition β (W.toWindow hW) γ M)
    (hZTop : partition β (W.toWindow hW) γ M < ⊤)
    (h0 : (W.exterior γ).measure {0} = 0)
    (hLimits : ∀ x ∈ W.carrier, ∃ w : ℝ, 0 < w ∧
      Tendsto (exteriorWeightCutoff β (W.exterior γ) x) atTop (𝓝 w)) :
    W.exterior γ ∈ exteriorProductGoodSet β W hW a N := by
  let Λ := W.toWindow hW
  let ξ := W.exterior γ
  let n := γ.count W.carrier
  let r := repeatedReference a
  let l := fun x => (logExteriorLimit ξ x).toReal
  let G := fun η => (exteriorPotential Λ r N ξ η).toReal
  have hr (j : ℕ) : r j ∈ Configuration.fibre W.carrier j := repeatedReference_mem_fibre W a ha j
  have hLogs : ∀ b ∈ W.carrier, Tendsto (logExteriorCutoff ξ b) atTop (𝓝 (l b)) := by
    intro b hb
    have hAtom : ξ.measure {b} = 0 := by
      change γ.measure.restrict W.carrierᶜ {b} = 0
      rw [Measure.restrict_apply (measurableSet_singleton b),
        Set.singleton_inter_of_notMem (by simpa using hb), measure_empty]
    exact tendsto_logExteriorCutoff_logExteriorLimit hβ ξ b hAtom (hLimits b hb)
  obtain ⟨c, hc⟩ := moveLimit_log_energy_of_logExteriorCutoff_limits hM h0 l hLogs
  have hG (η : Configuration) (hη : η ∈ Configuration.fibre W.carrier n) :
      G η = M η - M (r n) := by
    have hEq := hM.exteriorPotential_eq (n := N) hr hCount hη
    simpa only [G, Λ, ξ, n, BoundedRegion.exterior, BoundedRegion.toWindow, EReal.toReal_coe]
      using congrArg EReal.toReal hEq
  have hAnchor : M (r n) = c - (n : ℝ) * l a := by
    have h := hc (fun _ : Fin n => a) (fun _ => ha)
    change M (Configuration.ofTuple (fun _ : Fin n => a)) = c - ∑ _ : Fin n, l a at h
    simpa only [r, repeatedReference, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hEnergy : ∀ x : Fin n → ℝ, (∀ i, x i ∈ W.carrier) →
      G (Configuration.ofTuple x) = ((n : ℝ) * l a) - ∑ i, l (x i) := by
    intro x hx
    have hc' : M (Configuration.ofTuple x) = c - ∑ i, l (x i) := hc x hx
    rw [hG _ (ofTuple_mem_fibre x hx), hc', hAnchor]
    ring
  have hGauge := canonicalGibbs_gauge β Λ γ M G (-M (r n))
    (fun η hη => by rw [hG η hη]; ring)
  have hPart : exteriorPartition β Λ r N ξ = partition β Λ γ G := by
    unfold exteriorPartition partition
    change (∫⁻ η, gibbsWeight β Λ G η ∂binomial Λ (N ξ)) = _
    rw [hCount]
    rfl
  have hGZ : 0 < exteriorPartition β Λ r N ξ ∧ exteriorPartition β Λ r N ξ < ⊤ := by
    rw [hPart, hGauge.2]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hZ₀.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZTop⟩
  refine ⟨⟨⟨⟨γ.restrict_inside W.measurable.compl, h0⟩, ?_⟩, hGZ⟩, ?_⟩
  · exact ae_restrict_of_forall_mem W.measurable (fun b hb => hLogs b hb)
  · apply mem_iUnion.mpr
    refine ⟨n, hCount, ?_⟩
    filter_upwards [ae_labelledInteriorVolume_mem_injective W hW n] with x hx
    have hWeight := gibbsWeight_ofTuple_eq_labelled_of_log_energy β Λ G l ((n : ℝ) * l a)
      x hx.1 hx.2 (hEnergy x hx.1)
    change gibbsWeight β Λ G (Configuration.ofTuple x) =
      paperReferenceScalar β a N ξ * labelledGibbsWeight β (paperExteriorWeight β ξ) x
    rw [paperReferenceScalar, hCount]
    exact hWeight

set_option maxHeartbeats 800000 in
theorem ae_exteriorProductGoodSet_of_canonicalDLR {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hI : UnitIntensity P)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (a : ℝ) (ha : a ∈ W.carrier)
    {N : Configuration → ℕ} (hN : Measurable N)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) :
    ∀ᵐ γ ∂(P : Measure Configuration), W.exterior γ ∈ exteriorProductGoodSet β W hW a N := by
  have h0 : ∀ᵐ γ ∂(P : Measure Configuration), γ.measure {0} = 0 := by
    apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton 0))).mp
    simpa using hI {0} (measurableSet_singleton 0) Bornology.isBounded_singleton
  obtain ⟨A, K, _, hA, _, _, hAdmissible, _⟩ := hP.2 (W.toWindow hW)
  filter_upwards [h0, hA, hCount, ae_all_exteriorWeight_limits_of_canonicalDLR hP]
    with γ hγ0 hγ hc hLimits
  obtain ⟨M, hM, hZ₀, hZTop, _⟩ := hAdmissible γ hγ
  have h0ext : (W.exterior γ).measure {0} = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (μ := γ.measure) (s := W.carrierᶜ) {0}).trans_eq hγ0
  exact exteriorProductGoodSet_of_isMoveLimit hP.1 W hW a ha hN γ hc hM hZ₀ hZTop h0ext (hLimits W)

/-- Positive-volume windows have the fixed exterior product kernel, with its
canonical conditional-law identification. -/
theorem exists_paperExteriorKernel_pos {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hRigid : NumberRigid P) (hI : UnitIntensity P)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) :
    ∃ κ : Kernel Configuration Configuration, IsExteriorGibbsKernel β P W κ ∧
      ∃ (N : Configuration → ℕ) (hN : Measurable N) (r : ℕ → Configuration),
        (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
        (∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
        (∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
          κ ξ = (exteriorGibbsKernel β (W.toWindow hW) r hN ξ).map (fun η => ξ.add η)) := by
  obtain ⟨N, hN, hCount⟩ := hRigid.exists_measurable_exterior_count W.measurable W.bounded
  obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero hW.ne'
  have hGood := ae_exteriorProductGoodSet_of_canonicalDLR hP hI W hW a ha hN hCount.symm
  have hGoodExt : ∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
      ξ ∈ exteriorProductGoodSet β W hW a N := by
    have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
    change ∀ᵐ ξ ∂(P : Measure Configuration).map W.exterior,
      ξ ∈ exteriorProductGoodSet β W hW a N
    exact (ae_map_iff hExt.aemeasurable (measurableSet_exteriorProductGoodSet β W hW a hN)).mpr hGood
  refine ⟨productExteriorKernel β W hW a hN,
    isExteriorGibbsKernel_productExteriorKernel W hW a ha hN hCount hGood,
    N, hN, repeatedReference a, (fun j => repeatedReference_mem_fibre W a ha j), hCount.symm, ?_⟩
  filter_upwards [hGoodExt] with ξ hξ
  rw [productExteriorKernel, Kernel.piecewise_apply, ite_eq_left hξ, glueKernel_apply]

theorem isExteriorGibbsKernel_id_of_volume_zero {β : ℝ} {P : PointProcess}
    (hI : UnitIntensity P) (W : BoundedRegion) (hW : volume W.carrier = 0) :
    IsExteriorGibbsKernel β P W Kernel.id := by
  let good := Configuration.Inside W.carrierᶜ ∩ {ξ : Configuration | ξ.measure {0} = 0}
  have hGoodMeas : MeasurableSet good :=
    (Configuration.measurableSet_inside W.measurable.compl).inter
      (measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton 0)) measurable_const)
  have h0 : ∀ᵐ γ ∂(P : Measure Configuration), γ.measure {0} = 0 := by
    apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton 0))).mp
    simpa using hI {0} (measurableSet_singleton 0) Bornology.isBounded_singleton
  have hCount : ∀ᵐ γ ∂(P : Measure Configuration), γ.count W.carrier = 0 :=
    (ae_exterior_eq_self_of_volume_zero hI W hW).mono (fun _ h => h.1)
  have hGood : ∀ᵐ γ ∂(P : Measure Configuration), W.exterior γ ∈ good := by
    filter_upwards [h0] with γ hγ
    refine ⟨γ.restrict_inside W.measurable.compl, le_antisymm ?_ bot_le⟩
    exact (Measure.restrict_le_self (μ := γ.measure) (s := W.carrierᶜ) {0}).trans_eq hγ
  refine ⟨inferInstance, (fun _ => 0), good, paperExteriorWeight β,
    measurable_const, hGoodMeas, hCount, hGood, ?_, ?_⟩
  · intro ξ hξ
    refine ⟨hξ.1, hξ.2,
      Measurable.of_uncurry_left (f := paperExteriorWeight β) (measurable_paperExteriorWeight β),
      ?_, ?_, ?_, ?_⟩
    · rw [Measure.restrict_eq_zero.mpr hW]
      simp
    · simp
    · simp
    · rw [goodExteriorLaw_zero]
      rfl
  · intro ξ _
    rfl

set_option maxHeartbeats 800000 in
theorem hasPaperDisintegration_of_canonicalDLR_numberRigid_unitIntensity {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hRigid : NumberRigid P) (hI : UnitIntensity P) :
    HasPaperDisintegration β P := by
  have hWindows : ∀ W : BoundedRegion, ∃ κ : Kernel Configuration Configuration,
      IsExteriorGibbsKernel β P W κ ∧
      ∀ hW : 0 < volume W.carrier,
        ∃ (N : Configuration → ℕ) (hN : Measurable N) (r : ℕ → Configuration),
          (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
          (∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
          (∀ᵐ ξ ∂exteriorMarginal P (W.toWindow hW),
            κ ξ = (exteriorGibbsKernel β (W.toWindow hW) r hN ξ).map (fun η => ξ.add η)) := by
    intro W
    by_cases hW : 0 < volume W.carrier
    · obtain ⟨κ, hκ, hIdentify⟩ := exists_paperExteriorKernel_pos hP hRigid hI W hW
      exact ⟨κ, hκ, fun _ => hIdentify⟩
    · exact ⟨Kernel.id, isExteriorGibbsKernel_id_of_volume_zero hI W
        (nonpos_iff_eq_zero.mp (not_lt.mp hW)), fun hPos => (hW hPos).elim⟩
  choose κ hκ hIdentify using hWindows
  let Γ : PaperGibbsSpecification β P := ⟨κ, hκ⟩
  refine ⟨Γ, hasExteriorDLR_of_ae_eq_canonical hP hI Γ ?_⟩
  intro W hW
  exact hIdentify W hW

theorem sineBetaLaw_hasPaperDisintegration (β : ℝ) (hβ : 0 < β) :
    HasPaperDisintegration β (sineBetaLaw β hβ) :=
  hasPaperDisintegration_of_canonicalDLR_numberRigid_unitIntensity
    (sineBetaLaw_canonicalDLR β hβ) (sineBetaLaw_numberRigid β hβ)
    ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)

end

end SineBetaTailTriviality

end
