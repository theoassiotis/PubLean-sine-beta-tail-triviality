module

public import SineBetaTailTriviality.ProofInputs
public import SineBetaTailTriviality.LocalizedTranslation
public import SineBetaDLR.ConfigurationStandardBorel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

/-- Closed integer boxes suffice for the raw exterior tail. -/
def extremalityBox (n : ℕ) : BoundedRegion where
  carrier := Icc (-(n : ℝ)) n
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc _ _

theorem exteriorSigma_antitone {B C : Set ℝ} (h : B ⊆ C) :
    exteriorSigma C ≤ exteriorSigma B := by
  apply iSup_le
  intro U
  let V : {D : Set ℝ // MeasurableSet D ∧ Bornology.IsBounded D ∧ D ⊆ Bᶜ} :=
    ⟨U.val, U.property.1, U.property.2.1, U.property.2.2.trans (compl_subset_compl.mpr h)⟩
  exact le_iSup (fun D : {D : Set ℝ // MeasurableSet D ∧ Bornology.IsBounded D ∧ D ⊆ Bᶜ} =>
    (inferInstance : MeasurableSpace ℝ≥0∞).comap (fun γ : Configuration => γ.measure D.val)) V

/-- The countable limsup selects a raw tail version, without commuting completion
with a decreasing intersection of sigma-fields. -/
theorem exists_tail_version_of_exterior_versions (P : PointProcess)
    (f : Configuration → ℝ≥0∞) (g : ℕ → Configuration → ℝ≥0∞)
    (hg : ∀ n, @Measurable Configuration ℝ≥0∞
      (exteriorSigma (extremalityBox n).carrier) _ (g n))
    (heq : ∀ n, g n =ᵐ[(P : Measure Configuration)] f) :
    ∃ h : Configuration → ℝ≥0∞,
      @Measurable Configuration ℝ≥0∞ tailSigma _ h ∧
      h =ᵐ[(P : Measure Configuration)] f := by
  let h : Configuration → ℝ≥0∞ := fun γ => limsup (fun n => g n γ) atTop
  refine ⟨h, ?_, ?_⟩
  · intro S hS
    apply measurableSet_iInf.mpr
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R.val
    let m := exteriorSigma (Icc (-R.val) R.val)
    have hgm (k : ℕ) (hk : N ≤ k) : @Measurable Configuration ℝ≥0∞ m _ (g k) := by
      apply (hg k).mono ?_ le_rfl
      apply exteriorSigma_antitone
      intro x hx
      have hkR : R.val ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast hk)
      exact ⟨(neg_le_neg hkR).trans hx.1, hx.2.trans hkR⟩
    have hm : @Measurable Configuration ℝ≥0∞ m _ h := by
      have hmask : ∀ k, @Measurable Configuration ℝ≥0∞ m _
          (fun γ => if N ≤ k then g k γ else 0) := by
        intro k
        split_ifs with hk
        · exact hgm k hk
        · exact measurable_const
      have hl := Measurable.limsup hmask
      convert hl using 1
      funext γ
      apply limsup_congr
      filter_upwards [eventually_ge_atTop N] with k hk
      simp [hk]
    exact hm hS
  · filter_upwards [ae_all_iff.mpr heq] with γ hγ
    simp [h, hγ]

/-- A raw-tail-measurable observable is constant almost everywhere under a
tail-trivial probability law. -/
theorem TailTrivial.ae_eq_const {P : PointProcess} (hP : TailTrivial P)
    {f : Configuration → ℝ≥0∞}
    (hf : @Measurable Configuration ℝ≥0∞ tailSigma _ f) :
    ∃ c : ℝ≥0∞, f =ᵐ[(P : Measure Configuration)] fun _ => c := by
  have hle : tailSigma ≤ Configuration.instMeasurableSpace :=
    (tailSigma_le_exterior (B := ∅) Bornology.isBounded_empty).trans (exteriorSigma_le _)
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hU
  have hT := hf hU
  rcases hP (f ⁻¹' U) hT with hz | ho
  · right
    exact (ae_iff.mpr (by simpa [Set.preimage] using hz))
  · left
    apply (ae_mem_iff_measure_eq ((hle _ hT).nullMeasurableSet)).mpr
    simpa using ho

theorem BoundedRegion.exterior_idempotent (W : BoundedRegion) (γ : Configuration) :
    W.exterior (W.exterior γ) = W.exterior γ := by
  apply Configuration.ext_measure
  exact Measure.restrict_restrict_of_subset (Subset.refl _)

theorem exterior_add_tuple (W : BoundedRegion) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ W.carrier) :
    W.exterior (η.add (Configuration.ofTuple x)) = η := by
  apply Configuration.ext_measure
  change (η.measure + ∑ i, Measure.dirac (x i)).restrict W.carrierᶜ = η.measure
  rw [Measure.restrict_add]
  have hzero : (∑ i, Measure.dirac (x i)).restrict W.carrierᶜ = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simp [Measure.finsetSum_apply, hx]
  rw [hzero, add_zero]
  exact Measure.restrict_eq_self_of_ae_mem hη

theorem PaperGibbsSpecification.ae_window_exterior_function
    {δ : Type*} [MeasurableSpace δ] [MeasurableSingletonClass δ] [MeasurableEq δ]
    {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion)
    (f : Configuration → δ)
    (hf : @Measurable Configuration δ (exteriorSigma W.carrier) _ f)
    (γ : Configuration) :
    ∀ᵐ ζ ∂Γ.window W γ, f ζ = f γ := by
  have hfa : Measurable f := hf.mono (exteriorSigma_le _) le_rfl
  have hfext : @Measurable Configuration δ
      (Configuration.instMeasurableSpace.comap W.exterior) _ f := by
    rw [exteriorSigma_eq_comap_restrict W.measurable] at hf
    exact hf
  rcases Γ.isExteriorGibbsKernel W with ⟨_, N, good, ω, _, _, _, _, hGood, hBad⟩
  change ∀ᵐ ζ ∂Γ.exteriorKernel W (W.exterior γ), f ζ = f γ
  by_cases hg : W.exterior γ ∈ good
  · rcases hGood (W.exterior γ) hg with ⟨hη, _, _, _, _, _, hκ⟩
    rw [hκ]
    let μ := (gibbsPartition β W (N (W.exterior γ)) (ω (W.exterior γ)))⁻¹ •
      (labelledInteriorVolume W (N (W.exterior γ))).withDensity
        (labelledGibbsWeight β (ω (W.exterior γ)))
    have hmap : Measurable (fun x : Fin (N (W.exterior γ)) → ℝ =>
        (W.exterior γ).add (Configuration.ofTuple x)) :=
      Configuration.measurable_add.comp
        (measurable_const.prodMk (Configuration.measurable_ofTuple _))
    change ∀ᵐ ζ ∂μ.map _, f ζ = f γ
    apply (ae_map_iff hmap.aemeasurable (measurableSet_eq_fun hfa measurable_const)).mpr
    have hx : ∀ᵐ x ∂labelledInteriorVolume W (N (W.exterior γ)), ∀ i, x i ∈ W.carrier := by
      apply ae_all_iff.mpr
      intro i
      exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem W.measurable)
    have hμ : μ ≪ labelledInteriorVolume W (N (W.exterior γ)) :=
      (withDensity_absolutelyContinuous _ _).smul_left _
    filter_upwards [hμ.ae_le hx] with x hx
    exact hfext.factorsThrough (exterior_add_tuple W _ hη x hx)
  · rw [hBad _ hg]
    apply (ae_dirac_iff (measurableSet_eq_fun hfa measurable_const)).mpr
    exact hfext.factorsThrough (W.exterior_idempotent γ)

/-- Resampling preserves the exterior pointwise almost surely under every
window law, including the specified null-exterior fallback. -/
theorem PaperGibbsSpecification.ae_window_exterior {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion) (γ : Configuration) :
    ∀ᵐ ζ ∂Γ.window W γ, W.exterior ζ = W.exterior γ := by
  have hf : @Measurable Configuration Configuration (exteriorSigma W.carrier)
      Configuration.instMeasurableSpace W.exterior := by
    rw [exteriorSigma_eq_comap_restrict W.measurable]
    exact comap_measurable _
  exact Γ.ae_window_exterior_function W W.exterior hf γ

theorem PaperGibbsSpecification.ae_exteriorKernel_exterior {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) :
    ∀ᵐ ζ ∂Γ.exteriorKernel W η, W.exterior ζ = η := by
  have hid : W.exterior η = η := by
    apply Configuration.ext_measure
    exact Measure.restrict_eq_self_of_ae_mem hη
  have h := Γ.ae_window_exterior W η
  change ∀ᵐ ζ ∂Γ.exteriorKernel W (W.exterior η), W.exterior ζ = W.exterior η at h
  simpa only [hid] using h

theorem PaperGibbsSpecification.measurable_window_apply {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (W : BoundedRegion) {A : Set Configuration}
    (hA : MeasurableSet A) :
    @Measurable Configuration ℝ≥0∞ (exteriorSigma W.carrier) _
      (fun γ => Γ.window W γ A) := by
  rw [exteriorSigma_eq_comap_restrict W.measurable]
  exact ((Γ.exteriorKernel W).measurable_coe hA).comp (comap_measurable _)

/-- Exterior weights pull through a common resampling kernel. -/
theorem PaperGibbsSpecification.lintegral_exterior_mul_window {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : IsFixedKernelGibbs Γ P)
    (W : BoundedRegion) (f : Configuration → ℝ≥0∞)
    (hf : @Measurable Configuration ℝ≥0∞ (exteriorSigma W.carrier) _ f)
    {A : Set Configuration} (hA : MeasurableSet A) :
    (∫⁻ γ, f γ * Γ.window W γ A ∂(P : Measure Configuration)) =
      ∫⁻ γ in A, f γ ∂(P : Measure Configuration) := by
  have hfa : Measurable f := hf.mono (exteriorSigma_le _) le_rfl
  have hInner (γ : Configuration) :
      (∫⁻ ζ, A.indicator f ζ ∂Γ.window W γ) = f γ * Γ.window W γ A := by
    calc
      _ = ∫⁻ ζ, A.indicator (fun _ => f γ) ζ ∂Γ.window W γ := by
        apply lintegral_congr_ae
        filter_upwards [Γ.ae_window_exterior_function W f hf γ] with ζ hζ
        by_cases hζA : ζ ∈ A <;> simp [hζA, hζ]
      _ = _ := by rw [lintegral_indicator hA, lintegral_const]; simp
  calc
    _ = ∫⁻ γ, ∫⁻ ζ, A.indicator f ζ ∂Γ.window W γ ∂(P : Measure Configuration) := by
      simp_rw [hInner]
    _ = ∫⁻ ζ, A.indicator f ζ ∂(P : Measure Configuration).bind (Γ.window W) :=
      (Measure.lintegral_bind (Γ.window W).measurable.aemeasurable
        (hfa.indicator hA).aemeasurable).symm
    _ = _ := by rw [hP W, lintegral_indicator hA]

/-- The trimmed Radon--Nikodym density is already a density on the whole space:
both laws use the same exterior-dependent resampling kernel. -/
theorem PaperGibbsSpecification.withDensity_trim_rnDeriv {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : IsFixedKernelGibbs Γ P)
    (ν : PointProcess) (hν : IsFixedKernelGibbs Γ ν)
    (hac : (ν : Measure Configuration) ≪ (P : Measure Configuration))
    (W : BoundedRegion) :
    (P : Measure Configuration).withDensity
      (((ν : Measure Configuration).trim (exteriorSigma_le W.carrier)).rnDeriv
        ((P : Measure Configuration).trim (exteriorSigma_le W.carrier))) = ν := by
  let hm := exteriorSigma_le W.carrier
  let r := ((ν : Measure Configuration).trim hm).rnDeriv ((P : Measure Configuration).trim hm)
  have hr : @Measurable Configuration ℝ≥0∞ (exteriorSigma W.carrier) _ r :=
    Measure.measurable_rnDeriv _ _
  have hTrim : ((P : Measure Configuration).trim hm).withDensity r =
      (ν : Measure Configuration).trim hm :=
    Measure.withDensity_rnDeriv_eq _ _ (hac.trim hm)
  apply Measure.ext
  intro A hA
  rw [withDensity_apply _ hA]
  calc
    _ = ∫⁻ γ, r γ * Γ.window W γ A ∂(P : Measure Configuration) :=
      (Γ.lintegral_exterior_mul_window hP W r hr hA).symm
    _ = ∫⁻ γ, r γ * Γ.window W γ A ∂(P : Measure Configuration).trim hm :=
      (lintegral_trim hm (hr.mul (Γ.measurable_window_apply W hA))).symm
    _ = ∫⁻ γ, Γ.window W γ A ∂((P : Measure Configuration).trim hm).withDensity r :=
      (lintegral_withDensity_eq_lintegral_mul _ hr (Γ.measurable_window_apply W hA)).symm
    _ = ∫⁻ γ, Γ.window W γ A ∂(ν : Measure Configuration).trim hm := by rw [hTrim]
    _ = ∫⁻ γ, Γ.window W γ A ∂(ν : Measure Configuration) :=
      lintegral_trim hm (Γ.measurable_window_apply W hA)
    _ = (ν : Measure Configuration).bind (Γ.window W) A :=
      (Measure.bind_apply hA (Γ.window W).measurable.aemeasurable).symm
    _ = _ := by rw [hν W]

/-- An absolutely continuous fixed-kernel solution has a raw tail density. -/
theorem PaperGibbsSpecification.exists_tail_rnDeriv {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : IsFixedKernelGibbs Γ P)
    (ν : PointProcess) (hν : IsFixedKernelGibbs Γ ν)
    (hac : (ν : Measure Configuration) ≪ (P : Measure Configuration)) :
    ∃ f : Configuration → ℝ≥0∞,
      @Measurable Configuration ℝ≥0∞ tailSigma _ f ∧
      f =ᵐ[(P : Measure Configuration)] (ν : Measure Configuration).rnDeriv P := by
  let g : ℕ → Configuration → ℝ≥0∞ := fun n =>
    ((ν : Measure Configuration).trim (exteriorSigma_le (extremalityBox n).carrier)).rnDeriv
      ((P : Measure Configuration).trim (exteriorSigma_le (extremalityBox n).carrier))
  have hg (n : ℕ) : @Measurable Configuration ℝ≥0∞
      (exteriorSigma (extremalityBox n).carrier) _ (g n) := Measure.measurable_rnDeriv _ _
  apply exists_tail_version_of_exterior_versions P _ g hg
  intro n
  have hd := Γ.withDensity_trim_rnDeriv hP ν hν hac (extremalityBox n)
  have h := Measure.rnDeriv_withDensity (P : Measure Configuration)
    ((hg n).mono (exteriorSigma_le _) le_rfl)
  rw [hd] at h
  exact h.symm

/-- The common-kernel density identity in the real conditional-expectation
form used in the paper. -/
theorem PaperGibbsSpecification.rnDeriv_ae_eq_exterior_condExp
    {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hP : IsFixedKernelGibbs Γ P)
    (ν : PointProcess) (hν : IsFixedKernelGibbs Γ ν)
    (hac : (ν : Measure Configuration) ≪ (P : Measure Configuration))
    (W : BoundedRegion) :
    (fun γ => ((ν : Measure Configuration).rnDeriv P γ).toReal) =ᵐ[(P : Measure Configuration)]
      (P : Measure Configuration)[fun γ => ((ν : Measure Configuration).rnDeriv P γ).toReal
        | exteriorSigma W.carrier] := by
  have hr := Measure.measurable_rnDeriv
    ((ν : Measure Configuration).trim (exteriorSigma_le W.carrier))
    ((P : Measure Configuration).trim (exteriorSigma_le W.carrier))
  have h := Measure.rnDeriv_withDensity (P : Measure Configuration)
    (hr.mono (exteriorSigma_le _) le_rfl)
  rw [Γ.withDensity_trim_rnDeriv hP ν hν hac W] at h
  have ht := ae_of_ae_trim (exteriorSigma_le W.carrier)
    (toReal_rnDeriv_trim (exteriorSigma_le W.carrier) hac)
  filter_upwards [h, ht] with γ hγ htγ
  exact (congrArg ENNReal.toReal hγ).trans htγ

/-- Every component in a nontrivial convex decomposition has bounded density. -/
theorem rnDeriv_le_inv_of_smul_le (P ν : PointProcess) {a : ℝ≥0}
    (ha : 0 < a) (hle : a • (ν : Measure Configuration) ≤ (P : Measure Configuration)) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      (ν : Measure Configuration).rnDeriv P γ ≤ (a : ℝ≥0∞)⁻¹ := by
  have h := Measure.rnDeriv_le_one_of_le hle
  filter_upwards [h, Measure.rnDeriv_smul_left (ν : Measure Configuration)
    (P : Measure Configuration) a] with γ hγ hscale
  rw [hscale] at hγ
  change (a : ℝ≥0∞) * (ν : Measure Configuration).rnDeriv P γ ≤ 1 at hγ
  have hmul : (a : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * (ν : Measure Configuration).rnDeriv P γ)
      ≤ (a : ℝ≥0∞)⁻¹ * 1 := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast ha.ne') (by simp),
    one_mul, mul_one] at hmul

/-- Tail triviality rules out every different absolutely continuous solution of
the same everywhere-defined Gibbs kernels. -/
theorem PaperGibbsSpecification.eq_of_absolutelyContinuous {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hTail : TailTrivial P)
    (hP : IsFixedKernelGibbs Γ P) (ν : PointProcess)
    (hν : IsFixedKernelGibbs Γ ν)
    (hac : (ν : Measure Configuration) ≪ (P : Measure Configuration)) : ν = P := by
  obtain ⟨f, hf, hfr⟩ := Γ.exists_tail_rnDeriv hP ν hν hac
  obtain ⟨c, hc⟩ := hTail.ae_eq_const hf
  have hd : (P : Measure Configuration).withDensity (fun _ => c) = ν := by
    rw [withDensity_congr_ae (hc.symm.trans hfr), Measure.withDensity_rnDeriv_eq _ _ hac]
  have hc1 : c = 1 := by
    have h := congrArg (fun μ : Measure Configuration => μ univ) hd
    simpa [withDensity_const] using h
  apply ProbabilityMeasure.toMeasure_injective
  simpa [hc1] using hd.symm

/-- Corollary 1.2 for the full fixed-kernel class, conditional only on tail
triviality and the reference law's invariance under the specified kernels. -/
theorem isExtremeFixedKernelGibbs_of_tailTrivial {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hTail : TailTrivial P)
    (hP : IsFixedKernelGibbs Γ P) : IsExtremeFixedKernelGibbs Γ P := by
  refine ⟨hP, ?_⟩
  intro ν₁ ν₂ a ha₀ ha₁ hν₁ hν₂ hdecomp
  have hle₁ : a • (ν₁ : Measure Configuration) ≤ (P : Measure Configuration) := by
    rw [hdecomp]
    exact le_add_of_nonneg_right bot_le
  have hle₂ : (1 - a) • (ν₂ : Measure Configuration) ≤ (P : Measure Configuration) := by
    rw [hdecomp]
    exact le_add_of_nonneg_left bot_le
  have hac₁ : (ν₁ : Measure Configuration) ≪ (P : Measure Configuration) :=
    (Measure.absolutelyContinuous_smul (by exact_mod_cast ha₀.ne')).trans
      (Measure.absolutelyContinuous_of_le hle₁)
  have hac₂ : (ν₂ : Measure Configuration) ≪ (P : Measure Configuration) :=
    (Measure.absolutelyContinuous_smul (by exact_mod_cast (tsub_pos_iff_lt.mpr ha₁).ne')).trans
      (Measure.absolutelyContinuous_of_le hle₂)
  exact ⟨Γ.eq_of_absolutelyContinuous hTail hP ν₁ hν₁ hac₁,
    Γ.eq_of_absolutelyContinuous hTail hP ν₂ hν₂ hac₂⟩

theorem goodExteriorLaw_congr_ae (β : ℝ) (W : BoundedRegion) (η : Configuration)
    (n : ℕ) {ω₁ ω₂ : ℝ → ℝ}
    (hω : ω₁ =ᵐ[volume.restrict W.carrier] ω₂) :
    goodExteriorLaw β W η n ω₁ = goodExteriorLaw β W η n ω₂ := by
  have hTuple : ∀ᵐ x ∂labelledInteriorVolume W n, ∀ i, ω₁ (x i) = ω₂ (x i) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => volume.restrict W.carrier) (i := i)).eventually hω
  have hWeight : labelledGibbsWeight β ω₁ =ᵐ[labelledInteriorVolume W n]
      labelledGibbsWeight β ω₂ := by
    filter_upwards [hTuple] with x hx
    simp only [labelledGibbsWeight]
    rw [show (∏ i : Fin n, ω₁ (x i)) = ∏ i : Fin n, ω₂ (x i) from
      Finset.prod_congr rfl (fun i _ => hx i)]
  have hZ : gibbsPartition β W n ω₁ = gibbsPartition β W n ω₂ :=
    lintegral_congr_ae hWeight
  simp only [goodExteriorLaw, hZ, withDensity_congr_ae hWeight]

/-- Choices of full exterior-measure good sets and versions of the exterior
weight change the kernels only on a reference-law null set. -/
theorem PaperGibbsSpecification.ae_window_eq {β : ℝ} {P : PointProcess}
    (Γ₁ Γ₂ : PaperGibbsSpecification β P) (W : BoundedRegion) :
    Γ₁.window W =ᵐ[(P : Measure Configuration)] Γ₂.window W := by
  rcases Γ₁.isExteriorGibbsKernel W with
    ⟨_, N₁, G₁, ω₁, _, _, hc₁, hg₁, hf₁, _⟩
  rcases Γ₂.isExteriorGibbsKernel W with
    ⟨_, N₂, G₂, ω₂, _, _, hc₂, hg₂, hf₂, _⟩
  filter_upwards [hc₁, hg₁, hc₂, hg₂] with γ hc₁ hg₁ hc₂ hg₂
  rcases hf₁ _ hg₁ with ⟨_, _, _, hw₁, _, _, hk₁⟩
  rcases hf₂ _ hg₂ with ⟨_, _, _, hw₂, _, _, hk₂⟩
  have hn : N₁ (W.exterior γ) = N₂ (W.exterior γ) := hc₁.symm.trans hc₂
  change Γ₁.exteriorKernel W (W.exterior γ) = Γ₂.exteriorKernel W (W.exterior γ)
  rw [hk₁, hk₂, ← hn]
  apply goodExteriorLaw_congr_ae
  filter_upwards [hw₁, hw₂] with x hx₁ hx₂
  exact tendsto_nhds_unique hx₁.2 hx₂.2

theorem PaperGibbsSpecification.isFixed_reference_of {β : ℝ} {P : PointProcess}
    (Γ₁ Γ₂ : PaperGibbsSpecification β P) (h : IsFixedKernelGibbs Γ₁ P) :
    IsFixedKernelGibbs Γ₂ P := by
  intro W
  rw [← Measure.bind_congr_right (Γ₁.ae_window_eq Γ₂ W)]
  exact h W

                                                                           
                                                                                
theorem corollary_1_2_of_theorem_1_1 (hTail : theorem_1_1)
    (hExists : ∀ (β : ℝ) (hβ : 0 < β),
      ∃ Γ : PaperGibbsSpecification β (sineBetaLaw β hβ),
        IsFixedKernelGibbs Γ (sineBetaLaw β hβ)) : corollary_1_2 := by
  intro β hβ
  obtain ⟨Γ₀, hΓ₀⟩ := hExists β hβ
  refine ⟨⟨Γ₀⟩, ?_⟩
  intro Γ
  exact isExtremeFixedKernelGibbs_of_tailTrivial Γ (hTail β hβ)
    (Γ₀.isFixed_reference_of Γ hΓ₀)

end

end SineBetaTailTriviality

end
