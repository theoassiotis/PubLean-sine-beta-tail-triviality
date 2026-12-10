module

public import SineBetaDLR.ExteriorGibbs
public import SineBetaDLR.DLRSimplicity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- Gluing a configuration carried by the window preserves the exterior. -/
theorem Configuration.restrict_compl_glue {s : Set ℝ} (hs : MeasurableSet s)
    (η γ : Configuration) (hη : η ∈ Configuration.Inside s) :
    (η.add (γ.restrict sᶜ hs.compl)).restrict sᶜ hs.compl = γ.restrict sᶜ hs.compl := by
  apply Configuration.ext_measure
  change (η.measure + γ.measure.restrict sᶜ).restrict sᶜ = γ.measure.restrict sᶜ
  rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hη,
    Measure.restrict_restrict hs.compl, inter_self, zero_add]

/-- The exterior marginal of the configuration law. -/
def exteriorMarginal (P : PointProcess) (Λ : Window) : Measure Configuration :=
  (P : Measure Configuration).map (fun γ => γ.restrict Λ.carrierᶜ Λ.measurable.compl)

/-- The joint law in the order exterior, interior used by the conditional Gibbs identity. -/
def exteriorInteriorLaw (P : PointProcess) (Λ : Window) :
    Measure (Configuration × Configuration) :=
  (P : Measure Configuration).map
    (fun γ => (γ.restrict Λ.carrierᶜ Λ.measurable.compl,
      γ.restrict Λ.carrier Λ.measurable))

instance exteriorMarginal_probability (P : PointProcess) (Λ : Window) :
    IsProbabilityMeasure (exteriorMarginal P Λ) :=
  (Measure.isProbabilityMeasure_map_iff
    (Configuration.measurable_restrict Λ.measurable.compl).aemeasurable).mpr inferInstance

private theorem measurable_exteriorInterior (Λ : Window) :
    Measurable (fun γ : Configuration => (γ.restrict Λ.carrierᶜ Λ.measurable.compl,
      γ.restrict Λ.carrier Λ.measurable)) :=
  (Configuration.measurable_restrict Λ.measurable.compl).prodMk
    (Configuration.measurable_restrict Λ.measurable)

/-- Under rigidity, the DLR identity is an iterated integral against an
exterior-Borel Markov kernel with the matched particle count. -/
theorem CanonicalDLR.integral_exteriorInterior {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier)
    (F : Configuration × Configuration → ℝ) (hF : Measurable F)
    (hBound : Bornology.IsBounded (range F)) :
    (∫ p, F p ∂exteriorInteriorLaw P Λ) =
      ∫ ξ, (∫ η, F (ξ, η) ∂exteriorGibbsKernel β Λ r hn ξ) ∂exteriorMarginal P Λ := by
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, hK, _hKm, hKA, hDLR⟩
  let out := fun γ : Configuration => γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let B := fun γ : Configuration => F (out γ, γ.restrict Λ.carrier Λ.measurable)
  have hB : Measurable B := hF.comp (measurable_exteriorInterior Λ)
  have hBoundB : Bornology.IsBounded (range B) :=
    hBound.subset (range_comp_subset_range _ F)
  have hInner : (fun γ => ∫ η, B (η.add (out γ)) ∂K γ) =ᵐ[(P : Measure Configuration)]
      (fun γ => ∫ η, F (out γ, η) ∂exteriorGibbsKernel β Λ r hn (out γ)) := by
    filter_upwards [hPA, hCount] with γ hγ hc
    obtain ⟨M, hM, hZ₀, hZTop, hKG⟩ := hKA γ hγ
    have hEq : exteriorGibbsKernel β Λ r hn (out γ) = K γ :=
      (hM.exteriorGibbsMeasure_eq hZ₀ hZTop hr hc).trans hKG.symm
    rw [hEq]
    apply integral_congr_ae
    have hInside : ∀ᵐ η ∂K γ, η ∈ Configuration.Inside Λ.carrier :=
      ae_iff.mpr (hK γ).2
    filter_upwards [hInside] with η hη
    dsimp only [B, out]
    rw [Configuration.restrict_glue Λ.measurable η γ hη,
      Configuration.restrict_compl_glue Λ.measurable η γ hη]
  have hG := hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := exteriorGibbsKernel β Λ r hn)
  unfold exteriorInteriorLaw exteriorMarginal
  rw [integral_map_of_stronglyMeasurable (measurable_exteriorInterior Λ) hF.stronglyMeasurable,
    integral_map_of_stronglyMeasurable
      (Configuration.measurable_restrict Λ.measurable.compl) hG]
  exact (hDLR B hB hBoundB).trans (integral_congr_ae hInner)

/-- The joint law factors as the exterior marginal followed by the conditional
Gibbs kernel. This is the measure form of the Section 4 conditioning step. -/
theorem CanonicalDLR.exteriorInteriorLaw_eq_compProd {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    exteriorInteriorLaw P Λ = (exteriorMarginal P Λ) ⊗ₘ exteriorGibbsKernel β Λ r hn := by
  ext T hT
  let F : Configuration × Configuration → ℝ := T.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hT
  have hBound : Bornology.IsBounded (range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro y ⟨w, rfl⟩
    by_cases hw : w ∈ T <;> simp [F, hw]
  have h := hP.integral_exteriorInterior Λ hr hn hCount F hF hBound
  have hInt : Integrable F ((exteriorMarginal P Λ) ⊗ₘ exteriorGibbsKernel β Λ r hn) :=
    (integrable_const (1 : ℝ)).indicator hT
  rw [← Measure.integral_compProd hInt] at h
  have hFinite : IsProbabilityMeasure (exteriorInteriorLaw P Λ) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_exteriorInterior Λ).aemeasurable).mpr inferInstance
  have hReal : (exteriorInteriorLaw P Λ T).toReal =
      (((exteriorMarginal P Λ) ⊗ₘ exteriorGibbsKernel β Λ r hn) T).toReal := by
    simpa [F, integral_indicator hT, setIntegral_const, Measure.real] using h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hReal

/-- The exterior version of the particle count is also the almost-sure count of
the conditional law under the exterior marginal. -/
theorem CanonicalDLR.ae_exteriorGibbs_mem_fibre {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    ∀ᵐ ξ ∂exteriorMarginal P Λ, ∀ᵐ η ∂exteriorGibbsKernel β Λ r hn ξ,
      η ∈ Configuration.fibre Λ.carrier (n ξ) := by
  let bad : Set (Configuration × Configuration) :=
    {p | p.2 ∉ Configuration.fibre Λ.carrier (n p.1)}
  have hBad : MeasurableSet bad := by
    suffices hGood : MeasurableSet {p : Configuration × Configuration |
        p.2.measure Λ.carrierᶜ = 0 ∧ p.2.measure Λ.carrier = (n p.1 : ℝ≥0∞)} by
      exact hGood.compl
    exact (measurableSet_eq_fun ((Configuration.measurable_apply Λ.measurable.compl).comp
      measurable_snd) measurable_const).inter (measurableSet_eq_fun
        ((Configuration.measurable_apply Λ.measurable).comp measurable_snd)
        ((measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp (hn.comp measurable_fst)))
  have hSections := (exteriorGibbsKernel β Λ r hn).measurable_kernel_prodMk_left hBad
  have hMeas : MeasurableSet {ξ : Configuration | ∀ᵐ η ∂exteriorGibbsKernel β Λ r hn ξ,
      η ∈ Configuration.fibre Λ.carrier (n ξ)} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun hSections measurable_const
  unfold exteriorMarginal
  rw [ae_map_iff (Configuration.measurable_restrict Λ.measurable.compl).aemeasurable hMeas]
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, _hK, _hKm, hKA, _hDLR⟩
  filter_upwards [hPA, hCount] with γ hγ hc
  obtain ⟨M, hM, hZ₀, hZTop, _hKG⟩ := hKA γ hγ
  change ∀ᵐ η ∂exteriorGibbsMeasure β Λ r n
    (γ.restrict Λ.carrierᶜ Λ.measurable.compl), _
  rw [hM.exteriorGibbsMeasure_eq hZ₀ hZTop hr hc, hc]
  exact ae_canonicalGibbs_mem_fibre β Λ γ M

/-- A canonical DLR solution with number rigidity admits the exterior-Borel
conditional Gibbs law of Section 4, on the exterior-determined fixed fibre. -/
theorem CanonicalDLR.exists_exteriorGibbsKernel {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hRigid : NumberRigid P) (Λ : Window) :
    ∃ (n : Configuration → ℕ) (hn : Measurable n) (r : ℕ → Configuration),
      (∀ j, r j ∈ Configuration.fibre Λ.carrier j ∧ (r j).Simple) ∧
      (∀ᵐ γ ∂(P : Measure Configuration),
        n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) ∧
      exteriorInteriorLaw P Λ = (exteriorMarginal P Λ) ⊗ₘ exteriorGibbsKernel β Λ r hn ∧
      (∀ᵐ ξ ∂exteriorMarginal P Λ, ∀ᵐ η ∂exteriorGibbsKernel β Λ r hn ξ,
        η ∈ Configuration.fibre Λ.carrier (n ξ)) := by
  obtain ⟨n, hn, hc⟩ := hRigid.exists_measurable_exterior_count Λ.measurable Λ.bounded
  obtain ⟨r, hr⟩ := exists_simple_fibre_reference Λ
  have hCount := hc.symm
  exact ⟨n, hn, r, hr, hCount,
    hP.exteriorInteriorLaw_eq_compProd Λ (fun j => (hr j).1) hn hCount,
    hP.ae_exteriorGibbs_mem_fibre Λ (fun j => (hr j).1) hn hCount⟩

end

end SineBetaDLR

end
