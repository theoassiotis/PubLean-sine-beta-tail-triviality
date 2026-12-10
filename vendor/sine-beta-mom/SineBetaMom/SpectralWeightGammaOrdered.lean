module

public import SineBetaMom.SpectralWeightGammaLaw
public import SineBetaMom.FiniteLabelRestoration
import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

abbrev SpectralGammaSource (n : ℕ) := Angles (n + 1) × (Fin (n + 1) → ℝ)

/-- The open, strictly increasing angular chamber, using radians. -/
def spectralGammaOrderedAngles (N : ℕ) : Set (Angles N) :=
  {θ | StrictMono θ ∧ ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}

theorem isOpen_spectralGammaOrderedAngles (N : ℕ) : IsOpen (spectralGammaOrderedAngles N) := by
  have he : spectralGammaOrderedAngles N =
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i < j, {θ : Angles N | θ i < θ j}) ∩
        (⋂ i : Fin N, (fun θ : Angles N => θ i) ⁻¹' Ioo (-Real.pi) Real.pi) := by
    ext θ
    simp [spectralGammaOrderedAngles, StrictMono]
  rw [he]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)).inter ?_
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem measurableSet_spectralGammaOrderedAngles (N : ℕ) : MeasurableSet (spectralGammaOrderedAngles N) :=
  (isOpen_spectralGammaOrderedAngles N).measurableSet

theorem ae_anglesVolume_open_chart (N : ℕ) :
    ∀ᵐ θ ∂anglesVolume N, ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi := by
  have hIncl : ∀ᵐ θ ∂anglesVolume N, θ ∈ Set.univ.pi (fun _ : Fin N => angleInterval) := by
    rw [anglesVolume_eq_restrict]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hNe : ∀ᵐ θ ∂anglesVolume N, ∀ i, θ i ≠ -Real.pi :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin N => angleVolume) i (-Real.pi)
  filter_upwards [hIncl, hNe] with θ hθ hn i
  have hh := hθ i (mem_univ i)
  exact ⟨lt_of_le_of_ne hh.1 (Ne.symm (hn i)), hh.2⟩

/-- Chart volume for the ordered spectral variables and positive raw masses. -/
noncomputable def spectralGammaOrderedSourceVolume (n : ℕ) : Measure (SpectralGammaSource n) :=
  (volume.restrict (spectralGammaOrderedAngles (n + 1))).prod (spectralGammaRawWeightVolume (n + 1))

def spectralGammaOrderedSourceDomain (n : ℕ) : Set (SpectralGammaSource n) :=
  spectralGammaOrderedAngles (n + 1) ×ˢ spectralGammaPositiveWeightSet (n + 1)

theorem isOpen_spectralGammaOrderedSourceDomain (n : ℕ) : IsOpen (spectralGammaOrderedSourceDomain n) :=
  (isOpen_spectralGammaOrderedAngles _).prod (isOpen_spectralGammaPositiveWeightSet _)

theorem spectralGammaOrderedSourceVolume_eq_restrict (n : ℕ) :
    spectralGammaOrderedSourceVolume n = volume.restrict (spectralGammaOrderedSourceDomain n) := by
  rw [spectralGammaOrderedSourceVolume, spectralGammaOrderedSourceDomain,
    spectralGammaRawWeightVolume_eq_restrict, Measure.volume_eq_prod, Measure.prod_restrict]

noncomputable def spectralGammaRawSourceLaw (β : ℝ) (n : ℕ) : Measure (SpectralGammaSource n) :=
  (circularLaw β (n + 1)).prod (spectralGammaRawWeightLaw (β / 2) (n + 1))

theorem spectralGammaRawSourceLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (spectralGammaRawSourceLaw β n) := by
  have := circularLaw_isProbabilityMeasure hβ.le (n + 1)
  have := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n + 1)
  unfold spectralGammaRawSourceLaw
  infer_instance

noncomputable def spectralGammaOrderedSourceLaw (β : ℝ) (n : ℕ) : Measure (SpectralGammaSource n) :=
  (spectralGammaOrderedSourceVolume n).withDensity (fun p =>
    ENNReal.ofReal (spectralGammaSourceDensity β p.1 p.2))

def spectralGammaOrderedSourceSet (n : ℕ) : Set (SpectralGammaSource n) :=
  spectralGammaOrderedAngles (n + 1) ×ˢ Set.univ

theorem measurableSet_spectralGammaOrderedSourceSet (n : ℕ) :
    MeasurableSet (spectralGammaOrderedSourceSet n) :=
  (measurableSet_spectralGammaOrderedAngles _).prod MeasurableSet.univ

theorem spectralGammaOrderedSourceLaw_eq_factorial_smul_restrict {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    spectralGammaOrderedSourceLaw β n =
      (Nat.factorial (n + 1) : ℝ≥0∞) • (spectralGammaRawSourceLaw β n).restrict
        (spectralGammaOrderedSourceSet n) := by
  let C := spectralGammaOrderedAngles (n + 1)
  let A := anglesVolume (n + 1)
  let W := spectralGammaRawWeightVolume (n + 1)
  let g (θ : Angles (n + 1)) := ENNReal.ofReal (circularWeight β θ / circularZ β (n + 1))
  let h (w : Fin (n + 1) → ℝ) := ENNReal.ofReal (∏ i, gammaPDFReal (β / 2) 1 (w i))
  have hg : Measurable g := ((continuous_circularWeight hβ.le _).measurable.div_const _).ennreal_ofReal
  have hh : Measurable h := (Finset.measurable_prod _ fun i _ =>
    (measurable_gammaPDFReal (β / 2) 1).comp (measurable_pi_apply i)).ennreal_ofReal
  have hJoint : Measurable (fun p : SpectralGammaSource n => g p.1 * h p.2) :=
    (hg.comp measurable_fst).mul (hh.comp measurable_snd)
  have hV : (A.prod W).restrict (spectralGammaOrderedSourceSet n) = spectralGammaOrderedSourceVolume n := by
    change (A.prod W).restrict (C ×ˢ Set.univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ, spectralGammaOrderedSourceVolume]
    have hC : C ⊆ Set.univ.pi (fun _ : Fin (n + 1) => angleInterval) := by
      intro θ hθ
      exact fun i _ => ⟨(hθ.2 i).1.le, (hθ.2 i).2⟩
    rw [show A = anglesVolume (n + 1) from rfl, anglesVolume_eq_restrict, Measure.restrict_restrict
      (measurableSet_spectralGammaOrderedAngles _), Set.inter_eq_left.mpr hC]
  have hLaw : spectralGammaRawSourceLaw β n =
      (A.prod W).withDensity (fun p : SpectralGammaSource n => g p.1 * h p.2) := by
    rw [spectralGammaRawSourceLaw, circularLaw,
      spectralGammaRawWeightLaw_eq_withDensity (half_pos hβ), prod_withDensity hg hh]
  rw [hLaw, restrict_withDensity (measurableSet_spectralGammaOrderedSourceSet n), hV,
    ← withDensity_smul _ hJoint,
    spectralGammaOrderedSourceLaw]
  congr 1
  funext p
  have hp : 0 ≤ circularWeight β p.1 / circularZ β (n + 1) :=
    div_nonneg (circularWeight_nonneg _ _) (circularZ_pos hβ.le _).le
  simp only [Pi.smul_apply, smul_eq_mul, g, h]
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold spectralGammaSourceDensity
  congr 1
  ring

def permuteSpectralGammaSource {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (p : SpectralGammaSource n) : SpectralGammaSource n :=
  (p.1 ∘ σ, p.2 ∘ σ)

theorem measurePreserving_permuteSpectralGammaRawSourceLaw {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (permuteSpectralGammaSource σ)
      (spectralGammaRawSourceLaw β n) (spectralGammaRawSourceLaw β n) := by
  let _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure (half_pos hβ) zero_lt_one
  let _ : IsProbabilityMeasure (circularLaw β (n + 1)) := circularLaw_isProbabilityMeasure hβ.le _
  let _ : IsProbabilityMeasure (spectralGammaRawWeightLaw (β / 2) (n + 1)) :=
    spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) _
  have hW := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => gammaMeasure (β / 2) 1) σ.symm
  have hw : MeasurePreserving (fun w : Fin (n + 1) → ℝ => w ∘ σ)
      (spectralGammaRawWeightLaw (β / 2) (n + 1)) (spectralGammaRawWeightLaw (β / 2) (n + 1)) := by
    unfold spectralGammaRawWeightLaw
    convert hW using 1
    funext w i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  exact (measurePreserving_permuteCircularLaw hβ.le σ).prod hw

private theorem permuted_spectralGamma_chambers_disjoint (n : ℕ) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin (n + 1)) =>
      permuteSpectralGammaSource σ ⁻¹' spectralGammaOrderedSourceSet n) := by
  intro σ τ hNe
  change Disjoint (permuteSpectralGammaSource σ ⁻¹' spectralGammaOrderedSourceSet n)
    (permuteSpectralGammaSource τ ⁻¹' spectralGammaOrderedSourceSet n)
  rw [Set.disjoint_left]
  intro p hσ hτ
  have hMonoσ : StrictMono (p.1 ∘ σ) := hσ.1.1
  have hMonoτ : StrictMono (p.1 ∘ τ) := hτ.1.1
  have hEqσ : p.1 ∘ σ = sortAngles p.1 :=
    (sortAngles_eq_of_monotone hMonoσ.monotone).symm.trans (sortAngles_comp_perm p.1 σ)
  have hEqτ : p.1 ∘ τ = sortAngles p.1 :=
    (sortAngles_eq_of_monotone hMonoτ.monotone).symm.trans (sortAngles_comp_perm p.1 τ)
  have hinj : Injective p.1 := by
    intro i j hi
    apply σ.symm.injective
    apply hMonoσ.injective
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  apply hNe
  apply Equiv.ext
  intro i
  exact hinj (congrFun (hEqσ.trans hEqτ.symm) i)

private theorem ae_mem_iUnion_permuted_spectralGamma_chambers (β : ℝ) (n : ℕ) :
    ∀ᵐ p ∂spectralGammaRawSourceLaw β n,
      p ∈ ⋃ σ : Equiv.Perm (Fin (n + 1)), permuteSpectralGammaSource σ ⁻¹' spectralGammaOrderedSourceSet n := by
  have hQ := Measure.quasiMeasurePreserving_fst (μ := circularLaw β (n + 1))
    (ν := spectralGammaRawWeightLaw (β / 2) (n + 1))
  have hChart := hQ.ae ((circularLaw_ac β _).ae_le (ae_anglesVolume_open_chart (n + 1)))
  have hInj := hQ.ae ((circularLaw_ac β _).ae_le (ae_anglesVolume_distinct (n + 1)))
  filter_upwards [hChart, hInj] with p hp hi
  obtain ⟨σ, hσ⟩ := exists_sortAngles_comp_perm p.1
  have hMono : Monotone (p.1 ∘ σ) := hσ ▸ monotone_sortAngles p.1
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  exact ⟨⟨hMono.strictMono_of_injective (hi.comp σ.injective), fun i => hp (σ i)⟩, Set.mem_univ _⟩

/-- An invariant observable has the same law on labelled and ordered
spectral variables. Independent raw masses are permuted with the angles. -/
theorem lintegral_spectralGammaRawSourceLaw_eq_ordered {β : ℝ} (hβ : 0 < β) (n : ℕ)
    {f : SpectralGammaSource n → ℝ≥0∞} (hf : Measurable f)
    (hInv : ∀ σ p, f (permuteSpectralGammaSource σ p) = f p) :
    (∫⁻ p, f p ∂spectralGammaRawSourceLaw β n) =
      ∫⁻ p, f p ∂spectralGammaOrderedSourceLaw β n := by
  let μ := spectralGammaRawSourceLaw β n
  let C := spectralGammaOrderedSourceSet n
  let U (σ : Equiv.Perm (Fin (n + 1))) := permuteSpectralGammaSource σ ⁻¹' C
  have hC := measurableSet_spectralGammaOrderedSourceSet n
  have hMP (σ : Equiv.Perm (Fin (n + 1))) := measurePreserving_permuteSpectralGammaRawSourceLaw hβ σ
  have hU (σ : Equiv.Perm (Fin (n + 1))) : MeasurableSet (U σ) := (hMP σ).measurable hC
  have hAlmost : (⋃ σ, U σ) =ᵐ[μ] (Set.univ : Set (SpectralGammaSource n)) := by
    filter_upwards [ae_mem_iUnion_permuted_spectralGamma_chambers β n] with p hp
    exact propext (iff_of_true hp (mem_univ p))
  have hTerm (σ : Equiv.Perm (Fin (n + 1))) : (∫⁻ p in U σ, f p ∂μ) = ∫⁻ p in C, f p ∂μ := by
    calc
      _ = ∫⁻ p in U σ, f (permuteSpectralGammaSource σ p) ∂μ := by simp_rw [hInv]
      _ = _ := (hMP σ).setLIntegral_comp_preimage hC hf
  change (∫⁻ p, f p ∂μ) = _
  rw [spectralGammaOrderedSourceLaw_eq_factorial_smul_restrict hβ n, lintegral_smul_measure]
  change _ = (Nat.factorial (n + 1) : ℝ≥0∞) * ∫⁻ p in C, f p ∂μ
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_congr_set hAlmost]
  rw [lintegral_iUnion hU (permuted_spectralGamma_chambers_disjoint n)]
  simp_rw [hTerm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

theorem spectralGammaOrderedSourceLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (spectralGammaOrderedSourceLaw β n) := by
  have := spectralGammaRawSourceLaw_isProbabilityMeasure hβ n
  refine ⟨?_⟩
  have he := lintegral_spectralGammaRawSourceLaw_eq_ordered hβ n
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const (by simp)
  simpa only [lintegral_one, measure_univ] using he.symm

theorem map_spectralGammaRawSourceLaw_eq_ordered {β : ℝ} (hβ : 0 < β) (n : ℕ)
    {X : Type*} [MeasurableSpace X] {F : SpectralGammaSource n → X} (hF : Measurable F)
    (hInv : ∀ σ p, F (permuteSpectralGammaSource σ p) = F p) :
    (spectralGammaRawSourceLaw β n).map F = (spectralGammaOrderedSourceLaw β n).map F := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hF, lintegral_map hf hF]
  exact lintegral_spectralGammaRawSourceLaw_eq_ordered hβ n (hf.comp hF)
    (by intro σ p; simp only [hInv])

end SineBetaMom

end
