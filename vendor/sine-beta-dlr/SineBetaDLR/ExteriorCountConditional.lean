module

public import SineBetaDLR.ExteriorConditional
public import SineBetaDLR.BinomialLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- The information held fixed by canonical resampling. -/
abbrev ExteriorCount := Configuration × ℕ

def exteriorCountDatum (Λ : Window) (γ : Configuration) : ExteriorCount :=
  (γ.restrict Λ.carrierᶜ Λ.measurable.compl, γ.count Λ.carrier)

theorem measurable_exteriorCountDatum (Λ : Window) :
    Measurable (exteriorCountDatum Λ) :=
  (Configuration.measurable_restrict Λ.measurable.compl).prodMk
    (Configuration.measurable_count Λ.measurable)

/-- The marked datum generates exactly the canonical DLR conditioning sigma-field. -/
theorem canonicalSigma_eq_comap_exteriorCountDatum (Λ : Window) :
    canonicalSigma Λ = (inferInstance : MeasurableSpace ExteriorCount).comap (exteriorCountDatum Λ) := by
  let d := exteriorCountDatum Λ
  let mConf := Configuration.instMeasurableSpace
  let mNat := (inferInstance : MeasurableSpace ℕ)
  let mD := @Prod.instMeasurableSpace Configuration ℕ mConf mNat
  let m := mD.comap d
  have hd : @Measurable Configuration ExteriorCount m mD d := comap_measurable d
  have hmeas (γ : Configuration) : γ.measure Λ.carrier = (γ.count Λ.carrier : ℝ≥0∞) :=
    γ.measure_eq_count Λ.measurable Λ.bounded
  change canonicalSigma Λ = m
  refine le_antisymm ?_ ?_
  · unfold canonicalSigma
    rw [exteriorSigma_eq_comap_restrict Λ.measurable]
    have hout : @Measurable Configuration Configuration m mConf
        (fun γ => γ.restrict Λ.carrierᶜ Λ.measurable.compl) := by
      exact (@measurable_fst Configuration ℕ mConf mNat).comp hd
    refine sup_le hout.comap_le ?_
    have hn : @Measurable Configuration ℝ≥0∞ m inferInstance
        (fun γ => ((d γ).2 : ℝ≥0∞)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hd.snd
    have hEq : (fun γ => ((d γ).2 : ℝ≥0∞)) = fun γ => γ.measure Λ.carrier :=
      funext fun γ => (hmeas γ).symm
    rw [hEq] at hn
    exact hn.comap_le
  · have hout : @Measurable Configuration Configuration (canonicalSigma Λ) mConf
        (fun γ => γ.restrict Λ.carrierᶜ Λ.measurable.compl) := by
      refine (comap_measurable (m := mConf) _).mono ?_ le_rfl
      rw [← exteriorSigma_eq_comap_restrict Λ.measurable]
      exact le_sup_left
    have hmass : @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
        (fun γ : Configuration => γ.measure Λ.carrier) :=
      (comap_measurable _).mono le_sup_right le_rfl
    have hc : @Measurable Configuration ℕ (canonicalSigma Λ) mNat
        (fun γ => γ.count Λ.carrier) :=
      Nat.measurable_floor.comp hmass.ennreal_toReal
    exact (hout.prodMk hc).comap_le

def exteriorCountMarginal (P : PointProcess) (Λ : Window) : Measure ExteriorCount :=
  (P : Measure Configuration).map (exteriorCountDatum Λ)

instance exteriorCountMarginal_probability (P : PointProcess) (Λ : Window) :
    IsProbabilityMeasure (exteriorCountMarginal P Λ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_exteriorCountDatum Λ).aemeasurable).mpr
    inferInstance

def exteriorCountInteriorLaw (P : PointProcess) (Λ : Window) :
    Measure (ExteriorCount × Configuration) :=
  (P : Measure Configuration).map
    (fun γ => (exteriorCountDatum Λ γ, γ.restrict Λ.carrier Λ.measurable))

theorem measurable_exteriorCountInterior (Λ : Window) :
    Measurable (fun γ : Configuration =>
      (exteriorCountDatum Λ γ, γ.restrict Λ.carrier Λ.measurable)) :=
  (measurable_exteriorCountDatum Λ).prodMk (Configuration.measurable_restrict Λ.measurable)

def exteriorCountGibbsKernel (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel ExteriorCount Configuration where
  toFun d := exteriorGibbsMeasure β Λ r (fun _ => d.2) d.1
  measurable' := measurable_from_prod_countable_left
    (fun _ => measurable_exteriorGibbsMeasure β Λ r measurable_const)

instance exteriorCountGibbsKernel_markov (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (exteriorCountGibbsKernel β Λ r) :=
  ⟨fun d => show IsProbabilityMeasure (exteriorGibbsKernel β Λ r
    (n := fun _ => d.2) measurable_const d.1) from inferInstance⟩

/-- Gluing a fixed-count replacement preserves both coordinates of the canonical datum. -/
theorem exteriorCountDatum_glue (Λ : Window) (γ η : Configuration)
    (hη : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    exteriorCountDatum Λ (η.add (exteriorCountDatum Λ γ).1) = exteriorCountDatum Λ γ := by
  refine Prod.ext (Configuration.restrict_compl_glue Λ.measurable η γ hη.1) ?_
  change (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).count Λ.carrier =
    γ.count Λ.carrier
  have hMass : (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).measure Λ.carrier =
      (γ.count Λ.carrier : ℝ≥0∞) := by
    change (η.measure + γ.measure.restrict Λ.carrierᶜ) Λ.carrier = _
    rw [Measure.add_apply, hη.2]
    rw [Measure.restrict_apply Λ.measurable, inter_compl_self, measure_empty, add_zero]
  rw [Configuration.measure_eq_count _ Λ.measurable Λ.bounded] at hMass
  exact_mod_cast hMass

/-- DLR factors over the exterior and the observed particle count. -/
theorem CanonicalDLR.integral_exteriorCountInterior {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (F : ExteriorCount × Configuration → ℝ) (hF : Measurable F)
    (hBound : Bornology.IsBounded (range F)) :
    (∫ p, F p ∂exteriorCountInteriorLaw P Λ) =
      ∫ d, (∫ η, F (d, η) ∂exteriorCountGibbsKernel β Λ r d) ∂exteriorCountMarginal P Λ := by
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, _hK, _hKm, hKA, hDLR⟩
  let B := fun γ : Configuration =>
    F (exteriorCountDatum Λ γ, γ.restrict Λ.carrier Λ.measurable)
  have hB : Measurable B := hF.comp (measurable_exteriorCountInterior Λ)
  have hBoundB : Bornology.IsBounded (range B) :=
    hBound.subset (range_comp_subset_range _ F)
  have hInner : (fun γ => ∫ η, B (η.add (exteriorCountDatum Λ γ).1) ∂K γ)
      =ᵐ[(P : Measure Configuration)]
      (fun γ => ∫ η, F (exteriorCountDatum Λ γ, η)
        ∂exteriorCountGibbsKernel β Λ r (exteriorCountDatum Λ γ)) := by
    filter_upwards [hPA] with γ hγ
    obtain ⟨M, hM, hZ₀, hZTop, hKG⟩ := hKA γ hγ
    have hEq : exteriorCountGibbsKernel β Λ r (exteriorCountDatum Λ γ) =
        canonicalGibbs β Λ γ M :=
      hM.exteriorGibbsMeasure_eq (n := fun _ => γ.count Λ.carrier) hZ₀ hZTop hr rfl
    rw [hEq, hKG]
    apply integral_congr_ae
    filter_upwards [ae_canonicalGibbs_mem_fibre β Λ γ M] with η hη
    dsimp only [B]
    rw [exteriorCountDatum_glue Λ γ η hη]
    exact congrArg (fun ζ => F (exteriorCountDatum Λ γ, ζ))
      (Configuration.restrict_glue Λ.measurable η γ hη.1)
  have hG := hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := exteriorCountGibbsKernel β Λ r)
  unfold exteriorCountInteriorLaw exteriorCountMarginal
  rw [integral_map_of_stronglyMeasurable (measurable_exteriorCountInterior Λ) hF.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (measurable_exteriorCountDatum Λ) hG]
  exact (hDLR B hB hBoundB).trans (integral_congr_ae hInner)

theorem CanonicalDLR.exteriorCountInteriorLaw_eq_compProd {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) :
    exteriorCountInteriorLaw P Λ =
      exteriorCountMarginal P Λ ⊗ₘ exteriorCountGibbsKernel β Λ r := by
  ext T hT
  let F : ExteriorCount × Configuration → ℝ := T.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hT
  have hBound : Bornology.IsBounded (range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro y ⟨w, rfl⟩
    by_cases hw : w ∈ T <;> simp [F, hw]
  have h := hP.integral_exteriorCountInterior Λ hr F hF hBound
  have hInt : Integrable F (exteriorCountMarginal P Λ ⊗ₘ exteriorCountGibbsKernel β Λ r) :=
    (integrable_const (1 : ℝ)).indicator hT
  rw [← Measure.integral_compProd hInt] at h
  have : IsProbabilityMeasure (exteriorCountInteriorLaw P Λ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_exteriorCountInterior Λ).aemeasurable).mpr
      inferInstance
  have hReal : (exteriorCountInteriorLaw P Λ T).toReal =
      ((exteriorCountMarginal P Λ ⊗ₘ exteriorCountGibbsKernel β Λ r) T).toReal := by
    simpa [F, integral_indicator hT, setIntegral_const, Measure.real] using h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hReal

end

end SineBetaDLR

end
