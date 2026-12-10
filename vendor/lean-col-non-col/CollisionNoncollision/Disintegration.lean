module

public import CollisionNoncollision.ConfigurationTopology
public import CollisionNoncollision.Statements
public import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The exterior/interior disintegration and the factorial sector integral in
(1.9), used in the proof of Lemma 3.1 and in (3.3)–(3.7). -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

theorem measurable_split (r : ℝ) :
    Measurable (fun θ : Configuration => (exterior r θ, interior r θ)) :=
  (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r).compl).prodMk
    (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r))

@[simp] theorem exterior_add_interior (r : ℝ) (θ : Configuration) :
    (exterior r θ).add (interior r θ) = θ := by
  apply SineBetaDLR.Configuration.ext_measure
  change θ.measure.restrict (window r)ᶜ + θ.measure.restrict (window r) = θ.measure
  rw [add_comm, Measure.restrict_add_restrict_compl (measurableSet_window r)]

theorem fst_splitLaw (μ : Law) (r : ℝ) : (splitLaw μ r).fst = exteriorLaw μ r := by
  unfold Measure.fst splitLaw exteriorLaw
  rw [Measure.map_map measurable_fst (measurable_split r)]
  rfl

theorem splitLaw_eq_compProd (μ : Law) (r : ℝ) :
    splitLaw μ r = (exteriorLaw μ r) ⊗ₘ insideGivenOutside μ r := by
  rw [← fst_splitLaw]
  exact ((splitLaw μ r).disintegrate (splitLaw μ r).condKernel).symm

/-- A finite kernel with the same split law is the canonical version
for exterior-almost every configuration. -/
theorem ae_eq_insideGivenOutside {μ : Law} {r : ℝ}
    (κ : Kernel Configuration Configuration) [IsFiniteKernel κ]
    (hκ : splitLaw μ r = (exteriorLaw μ r) ⊗ₘ κ) :
    κ =ᵐ[exteriorLaw μ r] insideGivenOutside μ r := by
  rw [← fst_splitLaw]
  exact eq_condKernel_of_measure_eq_compProd κ (by rwa [fst_splitLaw])

/-- Transfer an almost-everywhere statement under the joint split law into
separate exterior and conditional-interior almost-everywhere statements. -/
theorem ae_disintegrate {μ : Law} {r : ℝ} {P : Configuration × Configuration → Prop}
    (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ θ ∂(μ : Measure Configuration), P (exterior r θ, interior r θ)) :
    ∀ᵐ η ∂(exteriorLaw μ r), ∀ᵐ ξ ∂(insideGivenOutside μ r η), P (η, ξ) := by
  let : IsMarkovKernel (insideGivenOutside μ r) := by
    unfold insideGivenOutside
    infer_instance
  let : IsFiniteMeasure (exteriorLaw μ r) := by
    unfold exteriorLaw
    infer_instance
  have hsplit : ∀ᵐ p ∂(splitLaw μ r), P p := by
    unfold splitLaw
    exact (ae_map_iff (measurable_split r).aemeasurable hP).mpr h
  rw [splitLaw_eq_compProd] at hsplit
  exact Measure.ae_ae_of_ae_compProd hsplit

theorem insideGivenOutside_ae_inside (μ : Law) (r : ℝ) :
    ∀ᵐ η ∂(exteriorLaw μ r),
      ∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ ∈ SineBetaDLR.Configuration.Inside (window r) := by
  apply ae_disintegrate
    (measurable_snd (SineBetaDLR.Configuration.measurableSet_inside (measurableSet_window r)))
  exact Filter.Eventually.of_forall fun θ => θ.restrict_inside (measurableSet_window r)

/-- Integrating over configurations equals integrating over the conditional
interior and then the exterior marginal, with the configurations glued. -/
theorem lintegral_disintegrate (μ : Law) (r : ℝ) {f : Configuration → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ θ, f θ ∂(μ : Measure Configuration)) =
      ∫⁻ η, (∫⁻ ξ, f (η.add ξ) ∂(insideGivenOutside μ r η)) ∂(exteriorLaw μ r) := by
  let F := fun p : Configuration × Configuration => f (p.1.add p.2)
  have hF : Measurable F := hf.comp continuous_configurationAdd.measurable
  let : IsMarkovKernel (insideGivenOutside μ r) := by
    unfold insideGivenOutside
    infer_instance
  let : IsFiniteMeasure (exteriorLaw μ r) := by
    unfold exteriorLaw
    infer_instance
  calc
    _ = ∫⁻ p, F p ∂(splitLaw μ r) := by
      unfold splitLaw
      rw [lintegral_map hF (measurable_split r)]
      simp [F]
    _ = _ := by rw [splitLaw_eq_compProd, Measure.lintegral_compProd hF]

/-- Equation (1.9) tested against a nonnegative Borel function. The full sector
weight comes from the density, and the factor `1/n!` appears once. -/
theorem IsSectorDensity.ae_lintegral {μ : Law} {r : ℝ} {n : ℕ} {p : Density n}
    (hp : IsSectorDensity μ r n p) {F : Configuration × Configuration → ℝ≥0∞}
    (hF : Measurable F) :
    ∀ᵐ η ∂(exteriorLaw μ r),
      (∫⁻ ξ in insideSector r n, F (η, ξ) ∂(insideGivenOutside μ r η)) =
        (↑(n.factorial) : ℝ≥0∞)⁻¹ *
          (∫⁻ x, (p (η, x) : ℝ≥0∞) * F (η, SineBetaDLR.Configuration.ofTuple x)
            ∂(windowVolume r n)) := by
  filter_upwards [hp.2] with η hη
  have hFη : Measurable (fun ξ => F (η, ξ)) := hF.comp measurable_prodMk_left
  have hpη : Measurable (fun x => (p (η, x) : ℝ≥0∞)) :=
    (hp.1.comp measurable_prodMk_left).coe_nnreal_ennreal
  have hG : Measurable (fun x : Tuple n => F (η, SineBetaDLR.Configuration.ofTuple x)) :=
    hFη.comp (SineBetaDLR.Configuration.measurable_ofTuple n)
  change (∫⁻ ξ, F (η, ξ) ∂((insideGivenOutside μ r η).restrict (insideSector r n))) = _
  rw [hη.2.2.2, lintegral_smul_measure,
    lintegral_map hFη (SineBetaDLR.Configuration.measurable_ofTuple n)]
  change (↑(n.factorial) : ℝ≥0∞)⁻¹ *
    (∫⁻ x, F (η, SineBetaDLR.Configuration.ofTuple x)
      ∂(windowVolume r n).withDensity (fun x => (p (η, x) : ℝ≥0∞))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hpη hG]
  rfl

/-- Pull a configuration-law almost-everywhere predicate through the
conditional sector law and into its labelled weighted tuple domain. -/
theorem IsSectorDensity.ae_tuple_of_ae {μ : Law} {r : ℝ} {n : ℕ} {p : Density n}
    (hp : IsSectorDensity μ r n p) {P : Configuration → Prop}
    (hP : MeasurableSet {θ | P θ}) (h : ∀ᵐ θ ∂(μ : Measure Configuration), P θ) :
    ∀ᵐ η ∂(exteriorLaw μ r),
      ∀ᵐ x ∂(windowVolume r n).withDensity (fun x => (p (η, x) : ℝ≥0∞)),
        P (η.add (SineBetaDLR.Configuration.ofTuple x)) := by
  have hglue : ∀ᵐ η ∂(exteriorLaw μ r), ∀ᵐ ξ ∂(insideGivenOutside μ r η), P (η.add ξ) :=
    ae_disintegrate (continuous_configurationAdd.measurable hP) (by simpa using h)
  filter_upwards [hp.2, hglue] with η hη hae
  have hsector := ae_restrict_of_ae (s := insideSector r n) hae
  rw [hη.2.2.2, Measure.ae_ennreal_smul_measure_iff] at hsector
  · exact (ae_map_iff (SineBetaDLR.Configuration.measurable_ofTuple n).aemeasurable
      (continuous_configurationAdd.measurable.comp measurable_prodMk_left hP)).mp hsector
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

end

end CollisionNoncollision

end
