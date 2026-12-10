module

public import SineBetaDLR.AnalyticSelection
public import SineBetaDLR.ConfigurationStandardBorel
public import SineBetaDLR.MeasurableDivergence
public import SineBetaDLR.MeasurableFieldEnergy

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace SineBetaDLR

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

private theorem exists_codedField_lt_iff (hq : 1 ≤ q) (hq₂ : q < 2)
    (γ : Configuration) (a : EReal) :
    pointEnergy q γ < a ↔ ∃ ξ : CompatibleLocalFieldCode q,
      DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (ξ, X)) ∧
      codedFieldEnergy q (γ, ξ) < a := by
  rw [pointEnergy_lt_iff]
  constructor
  · rintro ⟨E, e, hL, hD, he, hlt⟩
    let ξ := codeLocalField q E hL
    have hAE := borelLocalFieldRepresentative_code_ae q E hL
    have hDc : DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (ξ, X)) :=
      hD.congr_ae hAE.symm
    have hEc := isFieldEnergy_codedFieldEnergy q (z := (γ, ξ)) hq hq₂ hDc
    have hEq : codedFieldEnergy q (γ, ξ) = e := tendsto_nhds_unique hEc (he.congr_ae hAE.symm)
    refine ⟨ξ, hDc, ?_⟩
    rw [hEq]
    exact hlt
  · rintro ⟨ξ, hD, hlt⟩
    exact ⟨_, _, locallyLq_borelLocalFieldRepresentative q ξ, hD,
      isFieldEnergy_codedFieldEnergy q (z := (γ, ξ)) hq hq₂ hD, hlt⟩

/-- The strict point-energy sublevel set is exactly a projection of the Borel
relation of compatible field codes with energy below the prescribed level. -/
theorem pointEnergy_sublevel_eq_projection (hq : 1 ≤ q) (hq₂ : q < 2)
    (b : Configuration → EReal) :
    {γ | pointEnergy q γ < b γ} =
      Prod.fst '' {z : ConfigFieldCode q |
        DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ∧
        codedFieldEnergy q z < b z.1} := by
  ext γ
  rw [mem_ofPred_eq, exists_codedField_lt_iff q hq hq₂ γ (b γ)]
  constructor
  · rintro ⟨ξ, hD, hE⟩
    exact ⟨(γ, ξ), ⟨hD, hE⟩, rfl⟩
  · rintro ⟨⟨x, ξ⟩, ⟨hD, hE⟩, rfl⟩
    exact ⟨ξ, hD, hE⟩

theorem measurableSet_codedFieldEnergy_sublevel {b : Configuration → EReal} (hb : Measurable b) :
    MeasurableSet {z : ConfigFieldCode q |
      DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ∧
      codedFieldEnergy q z < b z.1} :=
  (measurableSet_divergenceCompatible_code q).inter
    (measurableSet_lt (measurable_codedFieldEnergy q) (hb.comp measurable_fst))

/-- The infimum over compatible fields is measurable for the completion of
every finite configuration law. -/
theorem aemeasurable_pointEnergy (hq : 1 ≤ q) (hq₂ : q < 2)
    (μ : Measure Configuration) [IsFiniteMeasure μ] :
    AEMeasurable (pointEnergy q) μ := by
  apply NullMeasurable.aemeasurable
  change Measurable[NullMeasurableSpace.instMeasurableSpace (μ := μ), _] (pointEnergy q)
  rw [BorelSpace.measurable_eq (α := EReal), borel_eq_generateFrom_Iio]
  apply measurable_generateFrom
  rintro _ ⟨a, rfl⟩
  change NullMeasurableSet {γ | pointEnergy q γ < a} μ
  rw [pointEnergy_sublevel_eq_projection q hq hq₂ (fun _ => a)]
  exact AnalyticSelection.nullMeasurableSet_projection μ
    (measurableSet_codedFieldEnergy_sublevel q measurable_const)

theorem processEnergy_eq_ordinary_expectation (hq : 1 ≤ q) (hq₂ : q < 2) (P : PointProcess)
    (hf : processEnergy q P < ⊤) :
    processEnergy q P =
      ((∫ γ, (pointEnergy q γ).toReal ∂(P : Measure Configuration)) : ℝ) :=
  processEnergy_eq_integral_toReal q P _ (aemeasurable_pointEnergy q hq hq₂ _)
    (pointEnergy_ge_electricCutoffLowerBound hq hq₂) hf

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem locallyLq_zero : LocallyLq q (fun _ : Plane => (0 : Plane)) :=
  fun _ _ => MemLp.zero

/-- A finite-energy process admits a Borel choice of compatible fields with
additive energy error smaller than any fixed positive tolerance. -/
theorem exists_measurable_field_near_pointEnergy (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hf : processEnergy q P < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Configuration → CompatibleLocalFieldCode q, Measurable g ∧
      ∀ᵐ γ ∂(P : Measure Configuration),
        DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ, X)) ∧
        codedFieldEnergy q (γ, g γ) < pointEnergy q γ + (δ : EReal) := by
  let μ := (P : Measure Configuration)
  have hm := aemeasurable_pointEnergy q hq hq₂ μ
  let b : Configuration → EReal := fun γ => hm.mk (pointEnergy q) γ + (δ : EReal)
  have hb : Measurable b := hm.measurable_mk.add_const _
  let S : Set (ConfigFieldCode q) :=
    {z | DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ∧
      codedFieldEnergy q z < b z.1}
  let : Nonempty (CompatibleLocalFieldCode q) := ⟨codeLocalField q _ (locallyLq_zero q)⟩
  obtain ⟨g, hgm, hg⟩ := AnalyticSelection.exists_aemeasurable_selection μ
    (measurableSet_codedFieldEnergy_sublevel q hb : MeasurableSet S)
  refine ⟨hgm.mk g, hgm.measurable_mk, ?_⟩
  have ha := pointEnergy_ae_eq_coe_toReal q P _ hm
    (pointEnergy_ge_electricCutoffLowerBound hq hq₂) hf
  filter_upwards [ha, hm.ae_eq_mk, hgm.ae_eq_mk] with γ hγ hγm hgg
  have hlt : pointEnergy q γ < b γ := by
    change pointEnergy q γ < hm.mk (pointEnergy q) γ + (δ : EReal)
    rw [← hγm]
    let v := (pointEnergy q γ).toReal
    have hv : (v : EReal) = pointEnergy q γ := hγ
    rw [← hv, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)
  have hProj : γ ∈ Prod.fst '' S := by
    rw [← pointEnergy_sublevel_eq_projection q hq hq₂ b]
    exact hlt
  have h := hg γ hProj
  change DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ, X)) ∧
    codedFieldEnergy q (γ, g γ) < b γ at h
  simpa only [b, ← hγm, ← hgg] using h

end

end SineBetaDLR

end
