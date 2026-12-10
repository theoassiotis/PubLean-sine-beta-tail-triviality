module

public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.Conditioning
public import SineBetaDLR.Intensity
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
noncomputable section

namespace Configuration

/-- Jointly measurable sections may be counted against the varying configuration. -/
theorem measurable_section_count {T : Set ((Configuration × ℝ) × ℝ)}
    (hT : MeasurableSet T) :
    Measurable (fun p : Configuration × ℝ => p.1.measure (Prod.mk p ⁻¹' T)) := by
  let κ : Kernel (Configuration × ℝ) ℝ := countingKernel.comap Prod.fst measurable_fst
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hT

theorem measurable_singleton_mass :
    Measurable (fun p : Configuration × ℝ => p.1.measure {p.2}) := by
  have h := measurable_section_count (T := {p | p.2 = p.1.2})
    (measurableSet_eq_fun measurable_snd measurable_fst.snd)
  exact h

/-- Translation is jointly measurable in the configuration and displacement. -/
theorem measurable_translate_joint :
    Measurable (fun p : Configuration × ℝ => p.1.translate p.2) := by
  apply measurable_of_bounded_evaluations
  intro B hB _hb
  have h := measurable_section_count (T := {p | p.2 - p.1.2 ∈ B})
    (hB.preimage (measurable_snd.sub measurable_fst.snd))
  have heq (p : Configuration × ℝ) :
      (p.1.translate p.2).measure B = p.1.measure (Prod.mk p ⁻¹' {p | p.2 - p.1.2 ∈ B}) := by
    exact Measure.map_apply (measurable_id.sub_const p.2) hB
  simp_rw [heq]
  exact h

theorem dirac_le_of_one_le_singleton (γ : Configuration) {x : ℝ}
    (hx : 1 ≤ γ.measure {x}) : Measure.dirac x ≤ γ.measure := by
  apply Measure.le_iff.mpr
  intro S hS
  by_cases h : x ∈ S
  · rw [Measure.dirac_apply' x hS, indicator_of_mem h]
    exact hx.trans (measure_mono (singleton_subset_iff.mpr h))
  · simp [Measure.dirac_apply' x hS, h]

/-- Remove one occurrence of the sampled atom; a missing atom leaves the
configuration unchanged. This also handles configurations with multiplicities. -/
def eraseAtom (γ : Configuration) (x : ℝ) : Configuration where
  measure := if 1 ≤ γ.measure {x} then γ.measure - Measure.dirac x else γ.measure
  naturalMass S hS hb := by
    by_cases hx : 1 ≤ γ.measure {x}
    · rw [ite_eq_left hx, Measure.sub_apply hS (γ.dirac_le_of_one_le_singleton hx)]
      obtain ⟨n, hn⟩ := γ.naturalMass S hS hb
      by_cases h : x ∈ S
      · have hn' : 1 ≤ n := by
          have hl := hx.trans (measure_mono (singleton_subset_iff.mpr h))
          rw [hn] at hl
          exact_mod_cast hl
        refine ⟨n - 1, ?_⟩
        rw [Measure.dirac_apply' x hS, indicator_of_mem h, hn]
        change (n : ℝ≥0∞) - 1 = ((n - 1 : ℕ) : ℝ≥0∞)
        have hncast : (n : ℝ≥0∞) = ((n - 1 : ℕ) : ℝ≥0∞) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hn').symm
        rw [hncast, ENNReal.add_sub_cancel_right (by simp)]
      · exact ⟨n, by simp [Measure.dirac_apply' x hS, h, hn]⟩
    · simp only [ite_eq_right hx]
      exact γ.naturalMass S hS hb

theorem eraseAtom_measure_add_dirac (γ : Configuration) {x : ℝ}
    (hx : 1 ≤ γ.measure {x}) : (γ.eraseAtom x).measure + Measure.dirac x = γ.measure := by
  simp only [eraseAtom, ite_eq_left hx]
  exact Measure.sub_add_cancel_of_le (γ.dirac_le_of_one_le_singleton hx)

theorem measurable_eraseAtom :
    Measurable (fun p : Configuration × ℝ => p.1.eraseAtom p.2) := by
  apply measurable_of_bounded_evaluations
  intro B hB _hb
  have heq (p : Configuration × ℝ) : (p.1.eraseAtom p.2).measure B =
      if 1 ≤ p.1.measure {p.2} then p.1.measure B - Measure.dirac p.2 B else p.1.measure B := by
    by_cases hx : 1 ≤ p.1.measure {p.2}
    · simp only [eraseAtom, ite_eq_left hx]
      exact Measure.sub_apply hB (p.1.dirac_le_of_one_le_singleton hx)
    · simp [eraseAtom, hx]
  simp_rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_singleton_mass)
    (((measurable_apply hB).comp measurable_fst).sub
      ((Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp measurable_snd)))
    ((measurable_apply hB).comp measurable_fst)

/-- Remove the rooted occurrence and move its location to zero. -/
def reducedRoot (p : Configuration × ℝ) : Configuration :=
  (p.1.eraseAtom p.2).translate p.2

theorem measurable_reducedRoot : Measurable reducedRoot :=
  measurable_translate_joint.comp (measurable_eraseAtom.prodMk measurable_snd)

theorem translate_translate (γ : Configuration) (s t : ℝ) :
    (γ.translate s).translate t = γ.translate (s + t) := by
  apply ext_measure
  change (γ.measure.map (fun x => x - s)).map (fun x => x - t) =
    γ.measure.map (fun x => x - (s + t))
  rw [Measure.map_map (f := fun x : ℝ => x - s) (g := fun x : ℝ => x - t)
    (measurable_id.sub_const t) (measurable_id.sub_const s)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem translate_singleton_mass (γ : Configuration) (t x : ℝ) :
    (γ.translate t).measure {x - t} = γ.measure {x} := by
  change γ.measure.map (fun y => y - t) {x - t} = _
  rw [Measure.map_apply (f := fun y : ℝ => y - t) (measurable_id.sub_const t)
    (measurableSet_singleton _)]
  congr 1
  ext y
  simp

theorem eraseAtom_translate_of_atom (γ : Configuration) (t : ℝ) {x : ℝ}
    (hx : 1 ≤ γ.measure {x}) :
    (γ.translate t).eraseAtom (x - t) = (γ.eraseAtom x).translate t := by
  have hx' : 1 ≤ (γ.translate t).measure {x - t} := by rw [translate_singleton_mass]; exact hx
  have hleft := (γ.translate t).eraseAtom_measure_add_dirac hx'
  have hright : ((γ.eraseAtom x).translate t).measure + Measure.dirac (x - t) =
      (γ.translate t).measure := by
    change (γ.eraseAtom x).measure.map (fun y => y - t) + Measure.dirac (x - t) =
      γ.measure.map (fun y => y - t)
    rw [← Measure.map_dirac' (f := fun y : ℝ => y - t) (measurable_id.sub_const t) x,
      ← Measure.map_add _ _ (f := fun y : ℝ => y - t) (measurable_id.sub_const t),
      γ.eraseAtom_measure_add_dirac hx]
  apply ext_measure
  apply Measure.ext
  intro B hB
  have heq := congrArg (fun μ : Measure ℝ => μ B) (hleft.trans hright.symm)
  simp only [Measure.add_apply] at heq
  apply (ENNReal.add_right_inj (measure_ne_top (Measure.dirac (x - t)) B)).mp
  simpa only [add_comm] using heq

theorem reducedRoot_translate_of_atom (γ : Configuration) (t : ℝ) {x : ℝ}
    (hx : 1 ≤ γ.measure {x}) :
    reducedRoot (γ.translate t, x - t) = reducedRoot (γ, x) := by
  simp only [reducedRoot, eraseAtom_translate_of_atom γ t hx, translate_translate]
  congr 1
  ring

end Configuration

/-- The full Campbell measure before recentering or deleting an atom. -/
def campbellMeasure (P : PointProcess) : Measure (Configuration × ℝ) :=
  (P : Measure Configuration) ⊗ₘ countingKernel

theorem campbellMeasure_ae_atom (P : PointProcess) :
    ∀ᵐ p ∂campbellMeasure P, 1 ≤ p.1.measure {p.2} := by
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_le measurable_const Configuration.measurable_singleton_mass)
  apply ae_of_all
  intro γ
  filter_upwards [Measure.support_mem_ae (μ := γ.measure)] with x hx
  exact γ.one_le_measure_singleton_of_mem_support hx

/-- Translate a configuration and its sampled location by the same displacement. -/
def translateRoot (t : ℝ) (p : Configuration × ℝ) : Configuration × ℝ :=
  (p.1.translate t, p.2 - t)

private theorem measurable_translateRoot (t : ℝ) : Measurable (translateRoot t) :=
  ((Configuration.measurable_translate t).comp measurable_fst).prodMk
    (measurable_snd.sub_const t)

theorem campbellMeasure_map_translate {P : PointProcess} (hP : IsStationary P) (t : ℝ) :
    (campbellMeasure P).map (translateRoot t) = campbellMeasure P := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_translateRoot t) hB, campbellMeasure,
    Measure.compProd_apply (hB.preimage (measurable_translateRoot t)),
    Measure.compProd_apply hB]
  let G : Configuration → ℝ≥0∞ := fun γ => γ.measure (Prod.mk γ ⁻¹' B)
  have hG : Measurable G := Kernel.measurable_kernel_prodMk_left (κ := countingKernel) hB
  change (∫⁻ γ, γ.measure (Prod.mk γ ⁻¹' (translateRoot t ⁻¹' B))
    ∂(P : Measure Configuration)) = ∫⁻ γ, G γ ∂(P : Measure Configuration)
  calc
    _ = ∫⁻ γ, G (γ.translate t) ∂(P : Measure Configuration) := by
      apply lintegral_congr
      intro γ
      change γ.measure _ = γ.measure.map (fun x : ℝ => x - t) (Prod.mk (γ.translate t) ⁻¹' B)
      rw [Measure.map_apply (f := fun x : ℝ => x - t) (measurable_id.sub_const t)
        (measurable_prodMk_left hB)]
      rfl
    _ = _ := by
      rw [← lintegral_map' hG.aemeasurable (Configuration.measurable_translate t).aemeasurable,
        hP t]

/-- Retain the root location alongside its reduced, recentered configuration. -/
def rootPair (p : Configuration × ℝ) : ℝ × Configuration :=
  (p.2, Configuration.reducedRoot p)

private theorem measurable_rootPair : Measurable rootPair :=
  measurable_snd.prodMk Configuration.measurable_reducedRoot

/-- Campbell measure in root-location and reduced-recentered coordinates. -/
def rootedCampbellMeasure (P : PointProcess) : Measure (ℝ × Configuration) :=
  (campbellMeasure P).map rootPair

/-- Translate the root coordinate while keeping the recentered configuration fixed. -/
def spatialTranslate (t : ℝ) (p : ℝ × Configuration) : ℝ × Configuration :=
  (p.1 - t, p.2)

private theorem measurable_spatialTranslate (t : ℝ) : Measurable (spatialTranslate t) :=
  (measurable_fst.sub_const t).prodMk measurable_snd

theorem rootedCampbellMeasure_map_translate {P : PointProcess} (hP : IsStationary P) (t : ℝ) :
    (rootedCampbellMeasure P).map (spatialTranslate t) = rootedCampbellMeasure P := by
  rw [rootedCampbellMeasure,
    Measure.map_map (measurable_spatialTranslate t) measurable_rootPair]
  calc
    _ = (campbellMeasure P).map (rootPair ∘ translateRoot t) := by
      apply Measure.map_congr
      filter_upwards [campbellMeasure_ae_atom P] with p hp
      apply Prod.ext
      · rfl
      · exact (Configuration.reducedRoot_translate_of_atom p.1 t hp).symm
    _ = ((campbellMeasure P).map (translateRoot t)).map rootPair :=
      (Measure.map_map measurable_rootPair (measurable_translateRoot t)).symm
    _ = _ := by rw [campbellMeasure_map_translate hP t]

theorem rootedCampbellMeasure_prod_univ (P : PointProcess) {B : Set ℝ} (hB : MeasurableSet B) :
    rootedCampbellMeasure P (B ×ˢ univ) =
      ∫⁻ γ, γ.measure B ∂(P : Measure Configuration) := by
  rw [rootedCampbellMeasure, Measure.map_apply measurable_rootPair (hB.prod MeasurableSet.univ),
    campbellMeasure, Measure.compProd_apply
      ((hB.prod MeasurableSet.univ).preimage measurable_rootPair)]
  apply lintegral_congr
  intro γ
  change γ.measure _ = γ.measure B
  congr 1
  ext x
  simp [rootPair]

/-- Campbell rooting with root locations in the unit half-open interval. -/
def unitRootCampbellMeasure (P : PointProcess) : Measure (Configuration × ℝ) :=
  (P : Measure Configuration) ⊗ₘ restrictedCountKernel (Ico 0 1) measurableSet_Ico

private instance unitRootKernel_sFinite :
    IsSFiniteKernel (restrictedCountKernel (Ico 0 1) measurableSet_Ico) :=
  restrictedCountKernel_sFinite measurableSet_Ico (Metric.isBounded_Ico _ _)

theorem unitRootCampbellMeasure_univ (P : PointProcess) (hP : UnitIntensity P) :
    unitRootCampbellMeasure P univ = 1 := by
  rw [unitRootCampbellMeasure, Measure.compProd_apply MeasurableSet.univ]
  change (∫⁻ γ, γ.measure.restrict (Ico 0 1) univ ∂(P : Measure Configuration)) = 1
  simp only [Measure.restrict_apply_univ]
  rw [hP (Ico 0 1) measurableSet_Ico (Metric.isBounded_Ico _ _), Real.volume_Ico]
  norm_num

theorem unitRootCampbellMeasure_isProbability (P : PointProcess) (hP : UnitIntensity P) :
    IsProbabilityMeasure (unitRootCampbellMeasure P) :=
  ⟨unitRootCampbellMeasure_univ P hP⟩

/-- The sampled location is an actual occurrence, including multiplicities. -/
theorem unitRootCampbellMeasure_ae_atom (P : PointProcess) :
    ∀ᵐ p ∂unitRootCampbellMeasure P, 1 ≤ p.1.measure {p.2} := by
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_le measurable_const Configuration.measurable_singleton_mass)
  apply ae_of_all
  intro γ
  apply ae_restrict_of_ae
  filter_upwards [Measure.support_mem_ae (μ := γ.measure)] with x hx
  exact γ.one_le_measure_singleton_of_mem_support hx

/-- The reduced rooted law, before packaging its unit-intensity normalization. -/
def reducedPalmMeasure (P : PointProcess) : Measure Configuration :=
  (unitRootCampbellMeasure P).map Configuration.reducedRoot

theorem rootedCampbellMeasure_unit_prod (P : PointProcess) {A : Set Configuration}
    (hA : MeasurableSet A) :
    rootedCampbellMeasure P (Ico 0 1 ×ˢ A) = reducedPalmMeasure P A := by
  rw [rootedCampbellMeasure,
    Measure.map_apply measurable_rootPair (measurableSet_Ico.prod hA), campbellMeasure,
    Measure.compProd_apply ((measurableSet_Ico.prod hA).preimage measurable_rootPair),
    reducedPalmMeasure, Measure.map_apply Configuration.measurable_reducedRoot hA,
    unitRootCampbellMeasure,
    Measure.compProd_apply (hA.preimage Configuration.measurable_reducedRoot)]
  apply lintegral_congr
  intro γ
  change γ.measure _ = γ.measure.restrict (Ico 0 1) _
  rw [Measure.restrict_apply (measurable_prodMk_left
    (hA.preimage Configuration.measurable_reducedRoot))]
  congr 1
  ext x
  simp [rootPair, and_comm]

theorem reducedPalmMeasure_isProbability (P : PointProcess) (hP : UnitIntensity P) :
    IsProbabilityMeasure (reducedPalmMeasure P) := by
  let := unitRootCampbellMeasure_isProbability P hP
  exact Measure.isProbabilityMeasure_map_iff Configuration.measurable_reducedRoot.aemeasurable |>.mpr
    inferInstance

/-- Reduced Palm probability obtained by deleting and recentering a Campbell root. -/
def reducedPalm (P : PointProcess) (hP : UnitIntensity P) : PointProcess :=
  ⟨reducedPalmMeasure P, reducedPalmMeasure_isProbability P hP⟩

private def spatialCampbellSection (P : PointProcess) (A : Set Configuration) : Measure ℝ :=
  ((rootedCampbellMeasure P).restrict (univ ×ˢ A)).map Prod.fst

private theorem spatialCampbellSection_apply (P : PointProcess) {A : Set Configuration}
    (_hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    spatialCampbellSection P A B = rootedCampbellMeasure P (B ×ˢ A) := by
  rw [spatialCampbellSection, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (hB.preimage measurable_fst)]
  congr 1
  ext p
  simp

private theorem spatialCampbellSection_finiteOnCompacts (P : PointProcess) (hP : UnitIntensity P)
    {A : Set Configuration} (hA : MeasurableSet A) :
    IsFiniteMeasureOnCompacts (spatialCampbellSection P A) := by
  constructor
  intro K hK
  rw [spatialCampbellSection_apply P hA hK.measurableSet]
  calc
    _ ≤ rootedCampbellMeasure P (K ×ˢ univ) := measure_mono (prod_mono Subset.rfl (subset_univ _))
    _ = volume K := by
      rw [rootedCampbellMeasure_prod_univ P hK.measurableSet,
        hP K hK.measurableSet hK.isBounded]
    _ < ⊤ := hK.measure_lt_top

private theorem spatialCampbellSection_map_sub {P : PointProcess} (hP : IsStationary P)
    {A : Set Configuration} (hA : MeasurableSet A) (t : ℝ) :
    (spatialCampbellSection P A).map (fun x : ℝ => x - t) = spatialCampbellSection P A := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (f := fun x : ℝ => x - t) (measurable_id.sub_const t) hB,
    spatialCampbellSection_apply P hA (B := (fun x : ℝ => x - t) ⁻¹' B)
      (hB.preimage (measurable_id.sub_const t)),
    spatialCampbellSection_apply P hA hB]
  have h := congrArg (fun μ : Measure (ℝ × Configuration) => μ (B ×ˢ A))
    (rootedCampbellMeasure_map_translate hP t)
  rw [Measure.map_apply (measurable_spatialTranslate t) (hB.prod hA)] at h
  exact h

/-- Stationary unit-intensity Campbell rooting factors into Lebesgue root
location and the reduced Palm probability law. -/
theorem rootedCampbellMeasure_eq_volume_prod {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) :
    rootedCampbellMeasure P = (volume : Measure ℝ).prod (reducedPalmMeasure P) := by
  let := reducedPalmMeasure_isProbability P hP
  apply (Measure.prod_eq ?_).symm
  intro B A hB hA
  let μ := spatialCampbellSection P A
  let : IsFiniteMeasureOnCompacts μ := spatialCampbellSection_finiteOnCompacts P hP hA
  have hInv : Measure.IsAddLeftInvariant μ := by
    constructor
    intro t
    have heq : (fun x : ℝ => t + x) = fun x : ℝ => x - (-t) := by funext x; ring
    rw [heq]
    exact spatialCampbellSection_map_sub hS hA (-t)
  let : Measure.IsAddLeftInvariant μ := hInv
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • (volume : Measure ℝ) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μ volume⟩
  have hu := congrArg (fun ρ : Measure ℝ => ρ (Ico 0 1)) hc
  rw [spatialCampbellSection_apply P hA measurableSet_Ico,
    rootedCampbellMeasure_unit_prod P hA] at hu
  have hcoeff : (c : ℝ≥0∞) = reducedPalmMeasure P A := by
    rw [Measure.smul_apply, Real.volume_Ico] at hu
    norm_num only [sub_zero, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    exact hu.symm
  rw [← spatialCampbellSection_apply P hA hB]
  change μ B = _
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hcoeff, mul_comm]

/-- The refined Campbell formula for all nonnegative Borel root tests. -/
theorem lintegral_campbell_rooted {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) {G : ℝ × Configuration → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ γ, ∫⁻ x, G (x, Configuration.reducedRoot (γ, x)) ∂γ.measure
      ∂(P : Measure Configuration)) =
      ∫⁻ x, ∫⁻ η, G (x, η) ∂reducedPalmMeasure P ∂(volume : Measure ℝ) := by
  let := reducedPalmMeasure_isProbability P hP
  calc
    _ = ∫⁻ p, G (rootPair p) ∂campbellMeasure P :=
      (Measure.lintegral_compProd (f := fun p => G (rootPair p))
        (hG.comp measurable_rootPair)).symm
    _ = ∫⁻ q, G q ∂rootedCampbellMeasure P :=
      (lintegral_map' hG.aemeasurable measurable_rootPair.aemeasurable).symm
    _ = _ := by
      rw [rootedCampbellMeasure_eq_volume_prod hS hP]
      exact lintegral_prod G hG.aemeasurable

/-- A normalized nonnegative root density gives the same reduced Palm law. -/
theorem lintegral_campbell_rootDensity {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hwnorm : ∫⁻ x, w x ∂(volume : Measure ℝ) = 1)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ γ, ∫⁻ x, w x * F (Configuration.reducedRoot (γ, x)) ∂γ.measure
      ∂(P : Measure Configuration)) = ∫⁻ η, F η ∂reducedPalmMeasure P := by
  rw [lintegral_campbell_rooted hS hP
    (G := fun p => w p.1 * F p.2) ((hw.comp measurable_fst).mul (hF.comp measurable_snd))]
  simp_rw [lintegral_const_mul _ hF]
  rw [lintegral_mul_const _ hw, hwnorm, one_mul]

theorem lintegral_reducedPalmMeasure (P : PointProcess) {F : Configuration → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ η, F η ∂reducedPalmMeasure P) =
      ∫⁻ γ, ∫⁻ x in Ico (0 : ℝ) 1,
        F (Configuration.reducedRoot (γ, x)) ∂γ.measure ∂(P : Measure Configuration) := by
  rw [reducedPalmMeasure, lintegral_map' hF.aemeasurable
    Configuration.measurable_reducedRoot.aemeasurable,
    unitRootCampbellMeasure]
  rw [Measure.lintegral_compProd
    (f := fun p => F (Configuration.reducedRoot p))
    (hF.comp Configuration.measurable_reducedRoot)]
  rfl

/-- Exact bounded Borel Campbell test identity for the constructed reduced Palm law. -/
theorem integral_reducedPalm (P : PointProcess) (hP : UnitIntensity P)
    {F : Configuration → ℝ} (hF : Measurable F)
    (hB : Bornology.IsBounded (range F)) :
    (∫ η, F η ∂(reducedPalm P hP : Measure Configuration)) =
      ∫ γ, ∫ x in Ico (0 : ℝ) 1,
        F (Configuration.reducedRoot (γ, x)) ∂γ.measure ∂(P : Measure Configuration) := by
  let := unitRootCampbellMeasure_isProbability P hP
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  have hi : Integrable (fun p => F (Configuration.reducedRoot p)) (unitRootCampbellMeasure P) :=
    Integrable.of_bound (hF.comp Configuration.measurable_reducedRoot).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _ (mem_range_self _))
  change (∫ η, F η ∂(unitRootCampbellMeasure P).map Configuration.reducedRoot) = _
  rw [integral_map Configuration.measurable_reducedRoot.aemeasurable hF.aestronglyMeasurable]
  exact Measure.integral_compProd hi

end
end SineBetaDLR

end
