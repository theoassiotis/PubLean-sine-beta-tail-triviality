module

public import SineBetaDLR.CampbellRootObservable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal CompactlySupported BoundedContinuousFunction

namespace SineBetaDLR
noncomputable section

local instance campbellExpectationVagueTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

private theorem measurable_rootPair_expectation : Measurable rootPair :=
  measurable_snd.prodMk Configuration.measurable_reducedRoot

/-- The signed compact root test is integrable for the full Campbell measure. -/
theorem integrable_campbellRootJoint {P : PointProcess} (hS : IsStationary P)
    (hI : UnitIntensity P) (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    Integrable (fun p : Configuration × ℝ => χ p.2 * F (Configuration.reducedRoot p))
      (campbellMeasure P) := by
  let := reducedPalmMeasure_isProbability P hI
  let G : ℝ × Configuration → ℝ := fun q => χ q.1 * F q.2
  have hG : Measurable G := (χ.continuous.measurable.comp measurable_fst).mul
    (F.continuous.measurable.comp measurable_snd)
  have hF : Integrable F (reducedPalmMeasure P) := Integrable.of_bound
    F.continuous.measurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall F.norm_coe_le_norm)
  have hi : Integrable G (rootedCampbellMeasure P) := by
    rw [rootedCampbellMeasure_eq_volume_prod hS hI]
    exact (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).mul_prod hF
  exact (integrable_map_measure hG.aestronglyMeasurable
    measurable_rootPair_expectation.aemeasurable).mp hi

theorem integrable_campbellRootObservable {P : PointProcess} (hS : IsStationary P)
    (hI : UnitIntensity P) (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    Integrable (Configuration.campbellRootObservable χ F) (P : Measure Configuration) := by
  have hi := integrable_campbellRootJoint hS hI χ F
  have hnorm := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.2
  apply hnorm.mono' (Configuration.measurable_campbellRootObservable χ F).aestronglyMeasurable
  exact Eventually.of_forall (fun γ => norm_integral_le_integral_norm _)

/-- The signed real refined Campbell identity for compact continuous root
weights and bounded continuous reduced-configuration statistics. -/
theorem integral_campbellRootObservable {P : PointProcess} (hS : IsStationary P)
    (hI : UnitIntensity P) (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    (∫ γ, Configuration.campbellRootObservable χ F γ ∂(P : Measure Configuration)) =
      (∫ x : ℝ, χ x) * (∫ η, F η ∂reducedPalmMeasure P) := by
  let := reducedPalmMeasure_isProbability P hI
  let G : ℝ × Configuration → ℝ := fun q => χ q.1 * F q.2
  have hG : Measurable G := (χ.continuous.measurable.comp measurable_fst).mul
    (F.continuous.measurable.comp measurable_snd)
  calc
    _ = ∫ p : Configuration × ℝ, χ p.2 * F (Configuration.reducedRoot p)
        ∂campbellMeasure P :=
      (Measure.integral_compProd (integrable_campbellRootJoint hS hI χ F)).symm
    _ = ∫ q, G q ∂rootedCampbellMeasure P :=
      (integral_map measurable_rootPair_expectation.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by
      rw [rootedCampbellMeasure_eq_volume_prod hS hI]
      exact integral_prod_mul χ F

/-- A normalized continuous compact root weight gives exactly the reduced
Palm expectation, with no sign restriction on either test. -/
theorem integral_campbellRootObservable_of_integral_eq_one {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (χ : ℝ →C_c ℝ)
    (hχ : (∫ x : ℝ, χ x) = 1) (F : Configuration →ᵇ ℝ) :
    (∫ γ, Configuration.campbellRootObservable χ F γ ∂(P : Measure Configuration)) =
      ∫ η, F η ∂(reducedPalm P hI : Measure Configuration) := by
  rw [integral_campbellRootObservable hS hI, hχ, one_mul]
  rfl

/-- There is a nonnegative, compactly supported continuous root weight of
Lebesgue integral one. -/
theorem exists_normalized_rootWeight :
    ∃ χ : ℝ →C_c ℝ, (∀ x, 0 ≤ χ x) ∧ (∫ x : ℝ, χ x) = 1 := by
  obtain ⟨f, hf1, hfc, _, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) isOpen_univ (subset_univ _)
  have hfn (x : ℝ) : 0 ≤ f x := (hfr x).1
  have hf0 : f 0 = 1 := hf1 (mem_singleton 0)
  let a := ∫ x : ℝ, f x
  have ha : 0 < a := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hfn
    (by rw [hf0]; norm_num)
  let χ : ℝ →C_c ℝ := a⁻¹ • (⟨f, hfc⟩ : ℝ →C_c ℝ)
  refine ⟨χ, fun x => mul_nonneg (inv_nonneg.mpr ha.le) (hfn x), ?_⟩
  change (∫ x : ℝ, a⁻¹ * f x) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ ha.ne'

end
end SineBetaDLR
end
