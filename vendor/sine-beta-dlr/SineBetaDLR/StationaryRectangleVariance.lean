module

public import SineBetaDLR.RectangleFluxVolume
public import SineBetaDLR.StationaryVarianceFromFlux
public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.DilationMoments
public import SineBetaDLR.MeasurableFieldEnergy
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
namespace StationaryRectangleVariance
noncomputable section

open RectangleFlux

private theorem squared_discrepancy_arithmetic {d h v a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 < c)
    (herr : |d-(h+v)/c| ≤ a+b+2) :
    d^2 ≤ 8*a^2 + 8*b^2 + 16 + 4*((h/c)^2+(v/c)^2) := by
  have herr' : |d-h/c-v/c| ≤ a+b+2 := by
    convert herr using 1
    congr 1
    ring
  have hnon : 0 ≤ a+b+2 := by linarith
  have hs : (d-h/c-v/c)^2 ≤ (a+b+2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) herr' 2
  have hab : (a+b+2)^2 ≤ 4*a^2+4*b^2+8 := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-2)]
  have hd : d^2 ≤ 2*(d-h/c-v/c)^2 + 4*((h/c)^2+(v/c)^2) := by
    nlinarith [sq_nonneg (d-2*(h/c)-2*(v/c)), sq_nonneg (h/c-v/c)]
  linarith

/-- The actual rectangle identity gives a deterministic square-discrepancy
bound by two endpoint count squares and the two squared volume fluxes. -/
theorem discrepancy_sq_le_boundary_flux {L T ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hT : ε ≤ T)
    {γ : Configuration} {F : Plane → Plane}
    (hD : SmearedDivergenceCompatible ε γ F) (hF : LocallyIntegrable F volume) :
    ((γ.count (Icc (-L) L) : ℝ)-2*L)^2 ≤
      8*(γ.count (leftBoundary L ε) : ℝ)^2 + 8*(γ.count (rightBoundary L ε) : ℝ)^2 + 16 +
        4*(((∫ X, horizontalIntegrand L T F X)/(2*Real.pi))^2 +
          ((∫ X, verticalIntegrand L T F X)/(2*Real.pi))^2) :=
  squared_discrepancy_arithmetic (by positivity) (by positivity) (by positivity)
    (discrepancy_sub_flux_le_boundary hL hε hT hD hF)

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

                                                                          
def IsStationaryFieldLaw (μ : Measure (ConfigFieldCode q)) : Prop :=
  ∀ t : ℝ, μ.map ((configFieldHorizontalAction q).act t) = μ

def horizontalFlux (ε L T : ℝ) (z : ConfigFieldCode q) : ℝ :=
  ∫ X, horizontalIntegrand L T (fun Y => codedTruncatedField q ε (z,Y)) X

def verticalFlux (ε L T : ℝ) (z : ConfigFieldCode q) : ℝ :=
  ∫ X, verticalIntegrand L T (fun Y => codedTruncatedField q ε (z,Y)) X

theorem measurable_horizontalFlux (ε L T : ℝ) : Measurable (horizontalFlux q ε L T) := by
  have hc0 : Measurable (fun p : ConfigFieldCode q × Plane => p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp measurable_snd)
  have hc1 : Measurable (fun p : ConfigFieldCode q × Plane => p.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp measurable_snd)
  have hd := (horizontalCutoff_contDiff L).continuous_deriv (by simp)
  have hm : Measurable (fun p : ConfigFieldCode q × Plane =>
      horizontalIntegrand L T (fun Y => codedTruncatedField q ε (p.1,Y)) p.2) :=
    ((hd.measurable.comp hc0).mul ((verticalCutoff_contDiff T).continuous.measurable.comp hc1)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp
        (measurable_codedTruncatedField q ε))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_verticalFlux (ε L T : ℝ) : Measurable (verticalFlux q ε L T) := by
  have hc0 : Measurable (fun p : ConfigFieldCode q × Plane => p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp measurable_snd)
  have hc1 : Measurable (fun p : ConfigFieldCode q × Plane => p.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp measurable_snd)
  have hd := (verticalCutoff_contDiff T).continuous_deriv (by simp)
  have hm : Measurable (fun p : ConfigFieldCode q × Plane =>
      verticalIntegrand L T (fun Y => codedTruncatedField q ε (p.1,Y)) p.2) :=
    (((horizontalCutoff_contDiff L).continuous.measurable.comp hc0).mul (hd.measurable.comp hc1)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp
        (measurable_codedTruncatedField q ε))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def fieldMass (ε : ℝ) (S : Set Plane) (z : ConfigFieldCode q) : ℝ≥0∞ :=
  ∫⁻ X in S, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖^2)

theorem measurable_fieldMass (ε : ℝ) (S : Set Plane) : Measurable (fieldMass q ε S) :=
  ((measurable_codedTruncatedField q ε).norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'

/-- The actual expected squared-field density of the coded finite-cutoff field. -/
def expectedFieldDensity (μ : Measure (ConfigFieldCode q)) (ε : ℝ) (X : Plane) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖^2) ∂μ

theorem measurable_expectedFieldDensity (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε : ℝ) : Measurable (expectedFieldDensity q μ ε) :=
  ((measurable_codedTruncatedField q ε).norm.pow_const 2).ennreal_ofReal.lintegral_prod_left'

def expectedFieldMeasure (μ : Measure (ConfigFieldCode q)) (ε : ℝ) : Measure Plane :=
  volume.withDensity (expectedFieldDensity q μ ε)

/-- Tonelli identifies the expected energy measure with actual coupling expectations. -/
theorem expectedFieldMeasure_apply (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε : ℝ) {S : Set Plane} (hS : MeasurableSet S) :
    expectedFieldMeasure q μ ε S = ∫⁻ z, fieldMass q ε S z ∂μ := by
  rw [expectedFieldMeasure, withDensity_apply _ hS]
  exact lintegral_lintegral_swap
    (((measurable_codedTruncatedField q ε).norm.pow_const 2).ennreal_ofReal.comp measurable_swap).aemeasurable

/-- Stationarity of the checked code action gives actual horizontal invariance
of the expected finite-cutoff field energy measure. -/
theorem expectedFieldMeasure_map_sub (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε t : ℝ) :
    (expectedFieldMeasure q μ ε).map (fun X : Plane => X-onAxis t) = expectedFieldMeasure q μ ε := by
  apply Measure.ext
  intro S hS
  have hm : Measurable (fun X : Plane => X-onAxis t) := measurable_id.sub_const _
  rw [Measure.map_apply hm hS, expectedFieldMeasure_apply q μ ε (hS.preimage hm),
    expectedFieldMeasure_apply q μ ε hS]
  have hcode (z : ConfigFieldCode q) : fieldMass q ε S ((configFieldHorizontalAction q).act t z) =
      ∫⁻ X in S, ENNReal.ofReal (‖codedTruncatedField q ε (z,X+onAxis t)‖^2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (truncatedField_translateLocalFieldCode_ae q z.1 z.2 ε t)] with X hX
    exact congrArg (fun V : Plane => ENNReal.ofReal (‖V‖^2)) hX
  have he (z : ConfigFieldCode q) :
      fieldMass q ε ((fun X : Plane => X-onAxis t) ⁻¹' S) z =
        fieldMass q ε S ((configFieldHorizontalAction q).act t z) := by
    have hd : Measurable (fun X : Plane => ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖^2)) :=
      (((measurable_codedTruncatedField q ε).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
    have hp := (measurePreserving_add_right (volume : Measure Plane) (onAxis t)).setLIntegral_comp_preimage
      (hS.preimage hm) hd
    have hpre : (fun X : Plane => X+onAxis t) ⁻¹' ((fun X : Plane => X-onAxis t) ⁻¹' S) = S := by
      ext X
      simp
    rw [hpre] at hp
    exact hp.symm.trans (hcode z).symm
  simp_rw [he]
  rw [← lintegral_map' (measurable_fieldMass q ε S).aemeasurable
    ((configFieldHorizontalAction q).measurable_fixed t).aemeasurable, hStationary t]

/-- Horizontal energy measure after restricting to any measurable vertical set. -/
def horizontalEnergyMeasure (μ : Measure (ConfigFieldCode q)) (ε : ℝ) (B : Set ℝ) : Measure ℝ :=
  ((expectedFieldMeasure q μ ε).restrict {X : Plane | X 1 ∈ B}).map (fun X => X 0)

theorem horizontalEnergyMeasure_apply (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε : ℝ) (B : Set ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    horizontalEnergyMeasure q μ ε B A = expectedFieldMeasure q μ ε
      {X : Plane | X 0 ∈ A ∧ X 1 ∈ B} := by
  rw [horizontalEnergyMeasure, Measure.map_apply (f := fun X : Plane => X 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable hA,
    Measure.restrict_apply (t := (fun X : Plane => X 0) ⁻¹' A)
      (hA.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable)]
  rfl

theorem horizontalEnergyMeasure_map_sub (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (t : ℝ) :
    (horizontalEnergyMeasure q μ ε B).map (fun x : ℝ => x-t) = horizontalEnergyMeasure q μ ε B := by
  let ν := expectedFieldMeasure q μ ε
  let V : Set Plane := {X | X 1 ∈ B}
  have hv : MeasurableSet V := hB.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable
  have hm : Measurable (fun X : Plane => X-onAxis t) := measurable_id.sub_const _
  have hpre : (fun X : Plane => X-onAxis t) ⁻¹' V = V := by
    ext X
    change X 1 - 0 ∈ B ↔ X 1 ∈ B
    simp
  have hr : (ν.restrict V).map (fun X : Plane => X-onAxis t) = ν.restrict V := by
    have h := Measure.restrict_map (μ := ν) hm hv
    rw [expectedFieldMeasure_map_sub q μ hStationary ε t, hpre] at h
    exact h.symm
  change ((ν.restrict V).map (fun X : Plane => X 0)).map (fun x : ℝ => x-t) = _
  rw [Measure.map_map (g := fun x : ℝ => x-t) (f := fun X : Plane => X 0)
    (measurable_id.sub_const t) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable]
  have he : (fun x : ℝ => x-t) ∘ (fun X : Plane => X 0) =
      (fun X : Plane => X 0) ∘ (fun X : Plane => X-onAxis t) := rfl
  rw [he, ← Measure.map_map (g := fun X : Plane => X 0) (f := fun X : Plane => X-onAxis t)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable hm, hr]
  rfl

theorem horizontalEnergyMeasure_eq_smul_volume (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ c : ℝ≥0, horizontalEnergyMeasure q μ ε B = c • (volume : Measure ℝ) := by
  let ρ := horizontalEnergyMeasure q μ ε B
  have hunit : ρ (Icc (-1) 1) < ⊤ := by
    rw [horizontalEnergyMeasure_apply q μ ε B measurableSet_Icc]
    have hs : {X : Plane | X 0 ∈ Icc (-1) 1 ∧ X 1 ∈ B} ⊆ strip 1 := fun X hX => hX.1
    exact (measure_mono hs).trans_lt hFinite
  have hmap (t : ℝ) : ρ.map (fun x : ℝ => x-t) = ρ :=
    horizontalEnergyMeasure_map_sub q μ hStationary ε hB t
  let : Measure.IsAddLeftInvariant ρ := ⟨fun t => by
    have he : (fun x : ℝ => t+x) = fun x : ℝ => x-(-t) := by funext x; ring
    rw [he]
    exact hmap (-t)⟩
  let : IsLocallyFiniteMeasure ρ := ⟨fun x => by
    refine ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    have he : (fun y : ℝ => y-x) ⁻¹' Icc (-1) 1 = Icc (x-1) (x+1) := by
      ext y
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    have hh := congrArg (fun ρ : Measure ℝ => ρ (Icc (-1) 1)) (hmap x)
    rw [Measure.map_apply (f := fun y : ℝ => y-x) (measurable_id.sub_const x) measurableSet_Icc, he] at hh
    rw [hh]
    exact hunit⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul ρ volume⟩

/-- Expected energy in one horizontal unit cell and a vertical set. -/
def unitEnergy (μ : Measure (ConfigFieldCode q)) (ε : ℝ) (B : Set ℝ) : ℝ≥0∞ :=
  horizontalEnergyMeasure q μ ε B (Icc 0 1)

/-- Exact horizontal length normalization forced by stationarity, derived
from Haar uniqueness rather than assumed as an energy-intensity premise. -/
theorem horizontalEnergyMeasure_Icc (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    {B : Set ℝ} (hB : MeasurableSet B) (a b : ℝ) :
    horizontalEnergyMeasure q μ ε B (Icc a b) = unitEnergy q μ ε B * ENNReal.ofReal (b-a) := by
  obtain ⟨c,hc⟩ := horizontalEnergyMeasure_eq_smul_volume q μ hStationary ε hFinite hB
  have hunit : unitEnergy q μ ε B = (c : ℝ≥0∞) := by
    rw [unitEnergy, hc, Measure.smul_apply, Real.volume_Icc]
    simp
  rw [hc, Measure.smul_apply, Real.volume_Icc, hunit]
  rfl

/-- The nonnegative vertical-tail energy in one horizontal unit cell. -/
def energyTail (μ : Measure (ConfigFieldCode q)) (ε T : ℝ) : ℝ≥0∞ :=
  unitEnergy q μ ε {y : ℝ | T ≤ |y|}

/-- Finite expected unit-strip energy makes the actual vertical tail vanish. -/
theorem energyTail_tendsto_zero (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε : ℝ) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤) :
    Tendsto (energyTail q μ ε) atTop (𝓝 0) := by
  let ν := expectedFieldMeasure q μ ε
  let S : ℝ → Set Plane := fun T => {X | X 0 ∈ Icc 0 1 ∧ T ≤ |X 1|}
  have hx : Measurable (fun X : Plane => X 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable
  have hy : Measurable (fun X : Plane => |X 1|) := (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurable
  have hS (T : ℝ) : MeasurableSet (S T) := (measurableSet_Icc.preimage hx).inter
    (measurableSet_le measurable_const hy)
  have hanti : Antitone S := by intro a b hab X hX; exact ⟨hX.1,hab.trans hX.2⟩
  have hint : (⋂ T : ℝ, S T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hX
    have hh := (mem_iInter.mp hX (|X 1|+1)).2
    linarith
  have hfin : ν (S 0) < ⊤ := by
    have hs : S 0 ⊆ strip 1 := by
      intro X hX
      exact ⟨by linarith [hX.1.1],hX.1.2⟩
    exact (measure_mono hs).trans_lt hFinite
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun T => (hS T).nullMeasurableSet) hanti ⟨0,hfin.ne⟩
  have he (T : ℝ) : energyTail q μ ε T = ν (S T) :=
    horizontalEnergyMeasure_apply q μ ε _ measurableSet_Icc
  change Tendsto (fun T : ℝ => energyTail q μ ε T) atTop (𝓝 0)
  simp_rw [he]
  simpa only [hint, measure_empty, Function.comp_def] using ht

/-- Expected energy in the two horizontal boundary columns is uniformly
bounded, independently of their horizontal location and their height. -/
theorem expected_horizontalRegion_mass_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤) (L T : ℝ) :
    expectedFieldMeasure q μ ε (horizontalRegion L T) ≤ 2*unitEnergy q μ ε univ := by
  let A : Set Plane := {X | X 0 ∈ Icc (-L-1) (-L) ∧ X 1 ∈ (univ : Set ℝ)}
  let B : Set Plane := {X | X 0 ∈ Icc L (L+1) ∧ X 1 ∈ (univ : Set ℝ)}
  have hs : horizontalRegion L T ⊆ A ∪ B := by
    intro X hX
    obtain ⟨hlo,hhi,hy⟩ := hX
    by_cases hx : 0 ≤ X 0
    · apply Or.inr
      rw [abs_of_nonneg hx] at hlo hhi
      exact ⟨⟨hlo,hhi⟩,mem_univ _⟩
    · apply Or.inl
      rw [abs_of_neg (lt_of_not_ge hx)] at hlo hhi
      exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩
  have ha : expectedFieldMeasure q μ ε A = unitEnergy q μ ε univ := by
    rw [← horizontalEnergyMeasure_apply q μ ε univ measurableSet_Icc,
      horizontalEnergyMeasure_Icc q μ hStationary ε hFinite MeasurableSet.univ]
    simp [show -L - (-L-1) = 1 by ring]
  have hb : expectedFieldMeasure q μ ε B = unitEnergy q μ ε univ := by
    rw [← horizontalEnergyMeasure_apply q μ ε univ measurableSet_Icc,
      horizontalEnergyMeasure_Icc q μ hStationary ε hFinite MeasurableSet.univ]
    simp
  exact (measure_mono hs).trans ((measure_union_le _ _).trans_eq (by rw [ha,hb]; ring))

/-- Expected energy in the vertical tails is horizontal length times the
actual decaying unit-cell tail energy. -/
theorem expected_verticalRegion_mass_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤) (L T : ℝ) :
    expectedFieldMeasure q μ ε (verticalRegion L T) ≤
      energyTail q μ ε T * ENNReal.ofReal (2*(L+1)) := by
  have hs : verticalRegion L T ⊆
      {X : Plane | X 0 ∈ Icc (-(L+1)) (L+1) ∧ X 1 ∈ {y : ℝ | T ≤ |y|}} := by
    intro X hX
    exact ⟨abs_le.mp hX.1,hX.2.1⟩
  apply (measure_mono hs).trans_eq
  rw [← horizontalEnergyMeasure_apply q μ ε _ measurableSet_Icc,
    horizontalEnergyMeasure_Icc q μ hStationary ε hFinite
      (measurableSet_le measurable_const continuous_abs.measurable)]
  congr 1
  congr 1
  ring

/-- Scalar volume Cauchy–Schwarz, valid with extended energies and hence
without an auxiliary assumption that the field square is integrable. -/
theorem sq_integral_le_volume_mul_sq {S : Set Plane} {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure Plane)) :
    ENNReal.ofReal ((∫ X in S, f X)^2) ≤
      volume S * ∫⁻ X in S, ENNReal.ofReal ((f X)^2) := by
  let g : Plane → ℝ≥0∞ := fun X => ENNReal.ofReal |f X|
  have hg : AEMeasurable g (volume.restrict S) := hf.restrict.norm.aemeasurable.ennreal_ofReal
  have hp : ENNReal.ofReal |∫ X in S, f X| ≤ ∫⁻ X in S, g X := by
    simpa only [← ofReal_norm, Real.norm_eq_abs] using
      (enorm_integral_le_lintegral_enorm (μ := volume.restrict S) f)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff]) hg
    (measurable_const.aemeasurable : AEMeasurable (fun _ : Plane => (1 : ℝ≥0∞)) _)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at hcs
  have hs := pow_le_pow_left' (hp.trans hcs) 2
  have hr (z : ℝ≥0∞) : (z ^ ((1 : ℝ)/2))^2 = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow, hr, ENNReal.rpow_two] at hs
  have he (a : ℝ) : (ENNReal.ofReal |a|)^2 = ENNReal.ofReal (a^2) := by
    rw [← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
  simp_rw [g, he] at hs
  simpa only [mul_comm] using hs

private theorem measurable_horizontalIntegrand (ε L T : ℝ) :
    Measurable (fun p : ConfigFieldCode q × Plane =>
      horizontalIntegrand L T (fun Y => codedTruncatedField q ε (p.1,Y)) p.2) := by
  have hx : Measurable (fun p : ConfigFieldCode q × Plane => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp measurable_snd
  have hy : Measurable (fun p : ConfigFieldCode q × Plane => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp measurable_snd
  exact ((((horizontalCutoff_contDiff L).continuous_deriv (by simp)).measurable.comp hx).mul
    ((verticalCutoff_contDiff T).continuous.measurable.comp hy)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp
        (measurable_codedTruncatedField q ε))

private theorem measurable_verticalIntegrand (ε L T : ℝ) :
    Measurable (fun p : ConfigFieldCode q × Plane =>
      verticalIntegrand L T (fun Y => codedTruncatedField q ε (p.1,Y)) p.2) := by
  have hx : Measurable (fun p : ConfigFieldCode q × Plane => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.comp measurable_snd
  have hy : Measurable (fun p : ConfigFieldCode q × Plane => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp measurable_snd
  exact (((horizontalCutoff_contDiff L).continuous.measurable.comp hx).mul
    (((verticalCutoff_contDiff T).continuous_deriv (by simp)).measurable.comp hy)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp
        (measurable_codedTruncatedField q ε))

/-- Deterministic squared flux bounds on the actual coded truncated fields. -/
theorem coded_flux_sq_le {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    (ε L : ℝ) {T : ℝ} (hT : 0 < T) (z : ConfigFieldCode q) :
    (ENNReal.ofReal ((horizontalFlux q ε L T z)^2) ≤
      ENNReal.ofReal ((2*M)^2) * volume (horizontalRegion L T) * fieldMass q ε (horizontalRegion L T) z) ∧
    (ENNReal.ofReal ((verticalFlux q ε L T z)^2) ≤
      ENNReal.ofReal ((2*M/T)^2) * volume (verticalRegion L T) * fieldMass q ε (verticalRegion L T) z) := by
  let F : Plane → Plane := fun X => codedTruncatedField q ε (z,X)
  have hH : AEStronglyMeasurable (horizontalIntegrand L T F) volume :=
    ((measurable_horizontalIntegrand q ε L T).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hV : AEStronglyMeasurable (verticalIntegrand L T F) volume :=
    ((measurable_verticalIntegrand q ε L T).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom := flux_integrand_sq_bounds hM L hT F
  have hpH : (∫ X in horizontalRegion L T, horizontalIntegrand L T F X) = horizontalFlux q ε L T z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro X hX
    exact notMem_support.mp (fun hh => hX (support_horizontalIntegrand_subset hT F hh))
  have hpV : (∫ X in verticalRegion L T, verticalIntegrand L T F X) = verticalFlux q ε L T z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro X hX
    exact notMem_support.mp (fun hh => hX (support_verticalIntegrand_subset hT F hh))
  constructor
  · have h := sq_integral_le_volume_mul_sq (S := horizontalRegion L T) hH
    rw [hpH] at h
    apply h.trans
    have hb : (∫⁻ X in horizontalRegion L T, ENNReal.ofReal ((horizontalIntegrand L T F X)^2)) ≤
        ENNReal.ofReal ((2*M)^2) * fieldMass q ε (horizontalRegion L T) z := by
      unfold fieldMass
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro X
      change ENNReal.ofReal ((horizontalIntegrand L T F X)^2) ≤
        ENNReal.ofReal ((2*M)^2) * ENNReal.ofReal (‖F X‖^2)
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hdom X).1
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul_right hb (volume (horizontalRegion L T))
  · have h := sq_integral_le_volume_mul_sq (S := verticalRegion L T) hV
    rw [hpV] at h
    apply h.trans
    have hb : (∫⁻ X in verticalRegion L T, ENNReal.ofReal ((verticalIntegrand L T F X)^2)) ≤
        ENNReal.ofReal ((2*M/T)^2) * fieldMass q ε (verticalRegion L T) z := by
      unfold fieldMass
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro X
      change ENNReal.ofReal ((verticalIntegrand L T F X)^2) ≤
        ENNReal.ofReal ((2*M/T)^2) * ENNReal.ofReal (‖F X‖^2)
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hdom X).2
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul_right hb (volume (verticalRegion L T))

private theorem measurableSet_horizontalRegion (L T : ℝ) : MeasurableSet (horizontalRegion L T) := by
  have hx : Measurable (fun X : Plane => |X 0|) :=
    (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).measurable
  have hy : Measurable (fun X : Plane => |X 1|) :=
    (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurable
  exact (measurableSet_le measurable_const hx).inter
    ((measurableSet_le hx measurable_const).inter (measurableSet_le hy measurable_const))

private theorem measurableSet_verticalRegion (L T : ℝ) : MeasurableSet (verticalRegion L T) := by
  have hx : Measurable (fun X : Plane => |X 0|) :=
    (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).measurable
  have hy : Measurable (fun X : Plane => |X 1|) :=
    (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurable
  exact (measurableSet_le hx measurable_const).inter
    ((measurableSet_le measurable_const hy).inter (measurableSet_le hy measurable_const))

/-- Actual expected horizontal flux square is `O(T)`, with the constant
expressed by the expected field energy in one unit cell. -/
theorem expected_horizontalFlux_sq_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    (L : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ z, ENNReal.ofReal ((horizontalFlux q ε L T z)^2) ∂μ) ≤
      ENNReal.ofReal (64*M^2*T) * unitEnergy q μ ε univ := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((2*M)^2) * volume (horizontalRegion L T)
  have h0 : (∫⁻ z, ENNReal.ofReal ((horizontalFlux q ε L T z)^2) ∂μ) ≤
      C * expectedFieldMeasure q μ ε (horizontalRegion L T) := by
    rw [expectedFieldMeasure_apply q μ ε (measurableSet_horizontalRegion L T),
      ← lintegral_const_mul C (measurable_fieldMass q ε _)]
    exact lintegral_mono (fun z => (coded_flux_sq_le q hM ε L hT z).1)
  have hc : C ≤ ENNReal.ofReal ((2*M)^2) * ENNReal.ofReal (8*T) :=
    mul_le_mul_right (volume_horizontalRegion_le L hT.le) _
  calc
    _ ≤ C * expectedFieldMeasure q μ ε (horizontalRegion L T) := h0
    _ ≤ (ENNReal.ofReal ((2*M)^2) * ENNReal.ofReal (8*T)) * (2*unitEnergy q μ ε univ) :=
      mul_le_mul' hc (expected_horizontalRegion_mass_le q μ hStationary ε hFinite L T)
    _ = _ := by
      have he : ENNReal.ofReal ((2*M)^2) * ENNReal.ofReal (8*T) * 2 = ENNReal.ofReal (64*M^2*T) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*M)^2*(8*T))]
        congr 1
        ring
      rw [← mul_assoc, he]

/-- Actual expected vertical flux square is `O((L+1)²/T)` times the actual
decaying unit-cell tail energy. -/
theorem expected_verticalFlux_sq_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    (∫⁻ z, ENNReal.ofReal ((verticalFlux q ε L T z)^2) ∂μ) ≤
      ENNReal.ofReal (32*M^2*(L+1)^2/T) * energyTail q μ ε T := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((2*M/T)^2) * volume (verticalRegion L T)
  have h0 : (∫⁻ z, ENNReal.ofReal ((verticalFlux q ε L T z)^2) ∂μ) ≤
      C * expectedFieldMeasure q μ ε (verticalRegion L T) := by
    rw [expectedFieldMeasure_apply q μ ε (measurableSet_verticalRegion L T),
      ← lintegral_const_mul C (measurable_fieldMass q ε _)]
    exact lintegral_mono (fun z => (coded_flux_sq_le q hM ε L hT z).2)
  have hc : C ≤ ENNReal.ofReal ((2*M/T)^2) * ENNReal.ofReal (4*(L+1)*T) :=
    mul_le_mul_right (volume_verticalRegion_le hL hT.le) _
  calc
    _ ≤ C * expectedFieldMeasure q μ ε (verticalRegion L T) := h0
    _ ≤ (ENNReal.ofReal ((2*M/T)^2) * ENNReal.ofReal (4*(L+1)*T)) *
        (energyTail q μ ε T * ENNReal.ofReal (2*(L+1))) :=
      mul_le_mul' hc (expected_verticalRegion_mass_le q μ hStationary ε hFinite L T)
    _ = _ := by
      have he : ENNReal.ofReal ((2*M/T)^2) * ENNReal.ofReal (4*(L+1)*T) *
          ENNReal.ofReal (2*(L+1)) = ENNReal.ofReal (32*M^2*(L+1)^2/T) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*M/T)^2*(4*(L+1)*T))]
        congr 1
        field_simp
        ring
      rw [mul_comm (energyTail q μ ε T), ← mul_assoc, he]

def countSquareMoment (μ : Measure (ConfigFieldCode q)) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z.1.count I : ℝ)^2) ∂μ

theorem unitEnergy_lt_top (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε : ℝ) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤) (B : Set ℝ) :
    unitEnergy q μ ε B < ⊤ := by
  rw [unitEnergy, horizontalEnergyMeasure_apply q μ ε B measurableSet_Icc]
  have hs : {X : Plane | X 0 ∈ Icc 0 1 ∧ X 1 ∈ B} ⊆ strip 1 := by
    intro X hX
    exact ⟨by linarith [hX.1.1],hX.1.2⟩
  exact (measure_mono hs).trans_lt hFinite

theorem expectedFieldMeasure_strip_lt_top (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (ε : ℝ)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤) (R : ℝ) :
    expectedFieldMeasure q μ ε (strip R) < ⊤ := by
  have hs : strip R = {X : Plane | X 0 ∈ Icc (-R) R ∧ X 1 ∈ (univ : Set ℝ)} := by
    ext X
    simp [strip]
  rw [hs, ← horizontalEnergyMeasure_apply q μ ε univ measurableSet_Icc,
    horizontalEnergyMeasure_Icc q μ hStationary ε hFinite MeasurableSet.univ]
  exact ENNReal.mul_lt_top (unitEnergy_lt_top q μ ε hFinite univ) ENNReal.ofReal_lt_top

/-- Local second count moments follow from the stationary coupling,
not from a separate discrepancy or count-moment premise. -/
theorem countSquareMoment_center_lt_top (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    {r : ℝ} (hr : 0 ≤ r) : countSquareMoment q μ (Icc (-r) r) < ⊤ := by
  apply StationaryCountMoments.lintegral_count_sq_lt_top μ Prod.fst
    (fun z X => codedTruncatedField q ε (z,X)) hε hr ?_ ?_ ?_
  · filter_upwards [hD] with z hz
    exact hz.truncated (locallyLq_borelLocalFieldRepresentative q z.2) hq hq₂ hε
  · exact ae_of_all _ fun z => ((locallyLq_borelLocalFieldRepresentative q z.2).truncatedField
      (zero_lt_one.trans_le hq) hq₂ (γ := z.1) (ε := ε)).aestronglyMeasurable
  · have hm := expectedFieldMeasure_apply q μ ε (measurableSet_strip (2*(r+ε)))
    apply (lintegral_mono (fun z => StationaryCountMoments.localFieldMass_le_strip
      (fun X => codedTruncatedField q ε (z,X)) (by linarith : 0 < r+ε))).trans_lt
    change (∫⁻ z, fieldMass q ε (strip (2*(r+ε))) z ∂μ) < ⊤
    rw [← hm]
    exact expectedFieldMeasure_strip_lt_top q μ hStationary ε hFinite _

private theorem count_translate_Icc (γ : Configuration) (a b t : ℝ) :
    (γ.translate t).count (Icc a b) = γ.count (Icc (a+t) (b+t)) := by
  have he : (fun x : ℝ => x-t) ⁻¹' Icc a b = Icc (a+t) (b+t) := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hm : (γ.translate t).measure (Icc a b) = γ.measure (Icc (a+t) (b+t)) := by
    change γ.measure.map (fun x : ℝ => x-t) (Icc a b) = _
    rw [Measure.map_apply (f := fun x : ℝ => x-t) (measurable_id.sub_const t) measurableSet_Icc, he]
  rw [(γ.translate t).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at hm
  exact_mod_cast hm

theorem countSquareMoment_translate (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (a b t : ℝ) :
    countSquareMoment q μ (Icc (a+t) (b+t)) = countSquareMoment q μ (Icc a b) := by
  have hf : Measurable (fun z : ConfigFieldCode q => ENNReal.ofReal ((z.1.count (Icc a b) : ℝ)^2)) :=
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((Configuration.measurable_count measurableSet_Icc).comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hh := lintegral_map' (μ := μ) hf.aemeasurable ((configFieldHorizontalAction q).measurable_fixed t).aemeasurable
  rw [hStationary t] at hh
  change countSquareMoment q μ (Icc a b) = ∫⁻ z, ENNReal.ofReal (((z.1.translate t).count (Icc a b) : ℝ)^2) ∂μ at hh
  simp_rw [count_translate_Icc] at hh
  exact hh.symm

private theorem countSquareMoment_mono (μ : Measure (ConfigFieldCode q))
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hbI : Bornology.IsBounded I) (hbJ : Bornology.IsBounded J) (hIJ : I ⊆ J) :
    countSquareMoment q μ I ≤ countSquareMoment q μ J := by
  apply lintegral_mono
  intro z
  have hh := measure_mono (μ := z.1.measure) hIJ
  rw [z.1.measure_eq_count hI hbI,z.1.measure_eq_count hJ hbJ] at hh
  have hr : (z.1.count I : ℝ) ≤ (z.1.count J : ℝ) := by exact_mod_cast hh
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hr 2)

/-- Stationarity bounds both translated endpoint square moments by one actual
fixed-window count square moment. -/
theorem boundary_countSquareMoment_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) {ε : ℝ} (_hε : 0 < ε) (L : ℝ) :
    countSquareMoment q μ (leftBoundary L ε) ≤ countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) ∧
      countSquareMoment q μ (rightBoundary L ε) ≤ countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) := by
  have hl : leftBoundary L ε = Icc ((-1-ε)+(-L)) (ε+(-L)) := by
    unfold leftBoundary
    congr 1 <;> ring
  have hr : rightBoundary L ε = Icc ((-ε)+L) ((1+ε)+L) := by
    unfold rightBoundary
    congr 1 <;> ring
  constructor
  · rw [hl,countSquareMoment_translate q μ hStationary]
    apply countSquareMoment_mono q μ measurableSet_Icc measurableSet_Icc
      (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _)
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  · rw [hr,countSquareMoment_translate q μ hStationary]
    apply countSquareMoment_mono q μ measurableSet_Icc measurableSet_Icc
      (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _)
    intro x hx
    constructor <;> linarith [hx.1,hx.2]

/-- Actual probability-coupling transfer, without assuming a discrepancy or
flux estimate in place of the proved rectangle identity. -/
theorem lintegral_discrepancy_sq_le (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hq : 1 ≤ q) (hq₂ : q < 2) {ε L T : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hT : ε ≤ T)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) :
    (∫⁻ z, ENNReal.ofReal (((z.1.count (Icc (-L) L) : ℝ)-2*L)^2) ∂μ) ≤
      8*(∫⁻ z, ENNReal.ofReal ((z.1.count (leftBoundary L ε) : ℝ)^2) ∂μ) +
      8*(∫⁻ z, ENNReal.ofReal ((z.1.count (rightBoundary L ε) : ℝ)^2) ∂μ) + 16 +
      4*((∫⁻ z, ENNReal.ofReal ((horizontalFlux q ε L T z/(2*Real.pi))^2) ∂μ) +
        ∫⁻ z, ENNReal.ofReal ((verticalFlux q ε L T z/(2*Real.pi))^2) ∂μ) := by
  have hmcount (I : Set ℝ) (hI : MeasurableSet I) :
      Measurable (fun z : ConfigFieldCode q => ENNReal.ofReal ((z.1.count I : ℝ)^2)) :=
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((Configuration.measurable_count hI).comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hmH := (((measurable_horizontalFlux q ε L T).div_const (2*Real.pi)).pow_const 2).ennreal_ofReal
  have hmV := (((measurable_verticalFlux q ε L T).div_const (2*Real.pi)).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, 8*ENNReal.ofReal ((z.1.count (leftBoundary L ε) : ℝ)^2) +
        8*ENNReal.ofReal ((z.1.count (rightBoundary L ε) : ℝ)^2) + 16 +
        4*(ENNReal.ofReal ((horizontalFlux q ε L T z/(2*Real.pi))^2) +
          ENNReal.ofReal ((verticalFlux q ε L T z/(2*Real.pi))^2)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hD] with z hz
      have hLq := locallyLq_borelLocalFieldRepresentative q z.2
      have htr := hLq.truncatedField (zero_lt_one.trans_le hq) hq₂ (γ := z.1) (ε := ε)
      have h := discrepancy_sq_le_boundary_flux hL hε hT (hz.truncated hLq hq hq₂ hε)
        (htr.locallyIntegrable hq)
      apply (ENNReal.ofReal_le_ofReal h).trans_eq
      repeat' rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rfl
    _ = _ := by
      let a := fun z : ConfigFieldCode q => ENNReal.ofReal ((z.1.count (leftBoundary L ε) : ℝ)^2)
      let b := fun z : ConfigFieldCode q => ENNReal.ofReal ((z.1.count (rightBoundary L ε) : ℝ)^2)
      let H := fun z => ENNReal.ofReal ((horizontalFlux q ε L T z/(2*Real.pi))^2)
      let V := fun z => ENNReal.ofReal ((verticalFlux q ε L T z/(2*Real.pi))^2)
      have ha : Measurable a := hmcount _ measurableSet_Icc
      have hb : Measurable b := hmcount _ measurableSet_Icc
      change (∫⁻ z, 8*a z + 8*b z + 16 + 4*(H z+V z) ∂μ) = _
      rw [lintegral_add_left (f := fun z => 8*a z+8*b z+16) (by fun_prop),
        lintegral_add_left (f := fun z => 8*a z+8*b z) (by fun_prop),
        lintegral_add_left (f := fun z => 8*a z) (by fun_prop),
        lintegral_const_mul _ ha, lintegral_const_mul _ hb,
        lintegral_const_mul _ (show Measurable (fun z => H z+V z) from hmH.add hmV),
        lintegral_add_left (f := H) hmH]
      simp [a,b,H,V]

def discrepancyMoment (μ : Measure (ConfigFieldCode q)) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (((z.1.count (Icc (-L) L) : ℝ)-2*L)^2) ∂μ

private theorem lintegral_normalized_square (μ : Measure (ConfigFieldCode q)) (f : ConfigFieldCode q → ℝ)
    (c : ℝ) : (∫⁻ z, ENNReal.ofReal ((f z/c)^2) ∂μ) =
      ENNReal.ofReal ((c⁻¹)^2) * ∫⁻ z, ENNReal.ofReal ((f z)^2) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- The assembled actual stationary two-scale estimate, before taking finite
real values. Every term on the right is an actual energy or count moment of
the given stationary coupling. -/
theorem discrepancyMoment_le_two_scale (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    {L T : ℝ} (hL : 0 ≤ L) (hT : ε ≤ T) :
    discrepancyMoment q μ L ≤
      16*countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) + 16 +
      4*ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*
        (ENNReal.ofReal (64*M^2*T)*unitEnergy q μ ε univ +
          ENNReal.ofReal (32*M^2*(L+1)^2/T)*energyTail q μ ε T) := by
  have hTp : 0 < T := hε.trans_le hT
  have h := lintegral_discrepancy_sq_le q μ hq hq₂ hε hL hT hD
  rw [lintegral_normalized_square,lintegral_normalized_square] at h
  have hb := boundary_countSquareMoment_le q μ hStationary hε L
  have hbl := hb.1
  have hbr := hb.2
  have hh := expected_horizontalFlux_sq_le q μ hStationary ε hFinite hM L hTp
  have hv := expected_verticalFlux_sq_le q μ hStationary ε hFinite hM hL hTp
  apply h.trans
  change 8*countSquareMoment q μ (leftBoundary L ε) + 8*countSquareMoment q μ (rightBoundary L ε) +16 +
    4*(ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*(∫⁻ z, ENNReal.ofReal ((horizontalFlux q ε L T z)^2) ∂μ) +
      ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*(∫⁻ z, ENNReal.ofReal ((verticalFlux q ε L T z)^2) ∂μ)) ≤ _
  calc
    _ ≤ 8*countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) +
        8*countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) +16 +
        4*(ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*(ENNReal.ofReal (64*M^2*T)*unitEnergy q μ ε univ) +
          ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*(ENNReal.ofReal (32*M^2*(L+1)^2/T)*energyTail q μ ε T)) := by
      gcongr
    _ = _ := by ring

/-- Finite real form of the actual stationary two-scale estimate. -/
theorem discrepancyMoment_toReal_le_two_scale (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    {L T : ℝ} (hL : 0 ≤ L) (hT : ε ≤ T) :
    (discrepancyMoment q μ L).toReal ≤
      16*(countSquareMoment q μ (Icc (-(1+ε)) (1+ε))).toReal + 16 +
      4*(((2*Real.pi)⁻¹)^2)*
        ((64*M^2*T)*(unitEnergy q μ ε univ).toReal +
          (32*M^2*(L+1)^2/T)*(energyTail q μ ε T).toReal) := by
  have hTp : 0 < T := hε.trans_le hT
  have hK := countSquareMoment_center_lt_top q μ hStationary hq hq₂ hε hFinite hD (r := 1+ε) (by linarith)
  have hU := unitEnergy_lt_top q μ ε hFinite univ
  have hτ := unitEnergy_lt_top q μ ε hFinite {y : ℝ | T ≤ |y|}
  have hKne := hK.ne
  have hUne := hU.ne
  have hτne : energyTail q μ ε T ≠ ⊤ := hτ.ne
  have he := discrepancyMoment_le_two_scale q μ hStationary hq hq₂ hε hFinite hD hM hL hT
  have hfin : 16*countSquareMoment q μ (Icc (-(1+ε)) (1+ε)) + 16 +
      4*ENNReal.ofReal (((2*Real.pi)⁻¹)^2)*
        (ENNReal.ofReal (64*M^2*T)*unitEnergy q μ ε univ +
          ENNReal.ofReal (32*M^2*(L+1)^2/T)*energyTail q μ ε T) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono hfin he
  repeat' rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul] at hr
  repeat' rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 64*M^2*T),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 32*M^2*(L+1)^2/T)] at hr
  exact hr

/-- The actual discrepancy moment is finite at every nonnegative radius. -/
theorem discrepancyMoment_lt_top (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    {L : ℝ} (hL : 0 ≤ L) : discrepancyMoment q μ L < ⊤ := by
  obtain ⟨M,_,hM⟩ := exists_transition_derivative_bound
  have hK := countSquareMoment_center_lt_top q μ hStationary hq hq₂ hε hFinite hD (r := 1+ε) (by linarith)
  have hU := unitEnergy_lt_top q μ ε hFinite univ
  have hτ := unitEnergy_lt_top q μ ε hFinite {y : ℝ | ε ≤ |y|}
  have hτne : energyTail q μ ε ε ≠ ⊤ := hτ.ne
  have he := discrepancyMoment_le_two_scale q μ hStationary hq hq₂ hε hFinite hD hM hL (le_refl ε)
  apply he.trans_lt
  finiteness

/-- Actual stationary field laws satisfy the real two-scale bound, with no
extra count, flux, or tail assumptions. -/
theorem exists_twoScaleBound (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) :
    ∃ C : ℝ, 0 ≤ C ∧ StationaryVarianceFromFlux.TwoScaleBound
      (fun L => (discrepancyMoment q μ L).toReal) (fun T => (energyTail q μ ε T).toReal) C := by
  obtain ⟨M,_,hM⟩ := exists_transition_derivative_bound
  let K : ℝ := (countSquareMoment q μ (Icc (-(1+ε)) (1+ε))).toReal
  let U : ℝ := (unitEnergy q μ ε univ).toReal
  let A : ℝ := ((2*Real.pi)⁻¹)^2
  let B : ℝ := 16*K+16
  let b : ℝ := 256*A*M^2*U
  let d : ℝ := 512*A*M^2
  let C : ℝ := B+b+d
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro L T hL hT
  let τ : ℝ := (energyTail q μ ε T).toReal
  let Y : ℝ := L^2/T*τ
  have hτ : 0 ≤ τ := ENNReal.toReal_nonneg
  have hTp : 0 < T := by linarith
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have he := discrepancyMoment_toReal_le_two_scale q μ hStationary hq hq₂ hε hFinite hD hM
    (show 0 ≤ L by linarith) (hεone.trans hT)
  have hquad : (L+1)^2 ≤ 4*L^2 := calc
    _ ≤ (2*L)^2 := pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hL]) 2
    _ = _ := by ring
  have hv : (32*M^2*(L+1)^2/T)*τ ≤ 128*M^2*Y := by
    dsimp only [Y]
    have hh := mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ 32*M^2/T*τ)
    convert hh using 1 <;> ring
  have hu : (discrepancyMoment q μ L).toReal ≤ B+b*T+d*Y := by
    apply he.trans
    change 16*K+16+4*A*((64*M^2*T)*U+(32*M^2*(L+1)^2/T)*τ) ≤ B+b*T+d*Y
    calc
      _ ≤ 16*K+16+4*A*((64*M^2*T)*U+128*M^2*Y) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) (by positivity))
      _ = _ := by
        dsimp only [B,b,d]
        ring
  apply hu.trans
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hbC : b ≤ C := by dsimp [C]; linarith
  have hdC : d ≤ C := by dsimp [C]; linarith
  have ht := mul_le_mul_of_nonneg_right hbC (show 0 ≤ T by linarith)
  have hy := mul_le_mul_of_nonneg_right hdC hY
  calc
    B+b*T+d*Y ≤ C+C*T+C*Y := add_le_add (add_le_add hBC ht) hy
    _ = C*(1+T+Y) := by ring

/-- Sublinear real discrepancy variance for the actual stationary finite-cutoff coupling. -/
theorem normalized_discrepancyMoment_toReal_tendsto_zero
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) :
    Tendsto (fun L : ℝ => (discrepancyMoment q μ L).toReal/L) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := exists_twoScaleBound q μ hStationary hq hq₂ hε hεone hFinite hD
  apply StationaryVarianceFromFlux.normalized_variance_tendsto_zero hC
    (fun _ _ => ENNReal.toReal_nonneg) hBound
  simpa only [ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (energyTail_tendsto_zero q μ ε hFinite)

/-- Extended-nonnegative form, matching the paper's actual discrepancy moments. -/
theorem normalized_discrepancyMoment_tendsto_zero
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) :
    Tendsto (fun L : ℝ => discrepancyMoment q μ L/ENNReal.ofReal L) atTop (𝓝 0) := by
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp
    (normalized_discrepancyMoment_toReal_tendsto_zero q μ hStationary hq hq₂ hε hεone hFinite hD)
  simp only [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change ENNReal.ofReal ((discrepancyMoment q μ L).toReal/L) = _
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_toReal
    (discrepancyMoment_lt_top q μ hStationary hq hq₂ hε hFinite hD hL.le).ne]

theorem configuration_stationary (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (P : PointProcess)
    (hMarginal : μ.map Prod.fst = (P : Measure Configuration)) : IsStationary P := by
  intro t
  rw [← hMarginal, Measure.map_map (Configuration.measurable_translate t) measurable_fst]
  have he : Configuration.translate t ∘ (Prod.fst : ConfigFieldCode q → Configuration) =
      Prod.fst ∘ (configFieldHorizontalAction q).act t := rfl
  rw [he, ← Measure.map_map measurable_fst ((configFieldHorizontalAction q).measurable_fixed t),hStationary t]

theorem discrepancyMoment_eq_countDiscrepancy (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (P : PointProcess)
    (hMarginal : μ.map Prod.fst = (P : Measure Configuration)) (L : ℝ) :
    discrepancyMoment q μ L = countDiscrepancySecondMoment P 0 (2*L) := by
  have hm : Measurable (fun γ : Configuration => ENNReal.ofReal (((γ.count (Icc (-L) L) : ℝ)-(L-(-L)))^2)) :=
    ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const _).pow_const 2).ennreal_ofReal
  have hc : discrepancyMoment q μ L = countDiscrepancySecondMoment P (-L) L := by
    rw [countDiscrepancySecondMoment, ← hMarginal, lintegral_map' hm.aemeasurable measurable_fst.aemeasurable]
    apply lintegral_congr
    intro z
    congr 1
    congr 1
    ring
  have ht := countDiscrepancySecondMoment_translate (configuration_stationary q μ hStationary P hMarginal) (-L) (2*L)
  rw [show -L+2*L=L by ring] at ht
  exact hc.trans ht

                                                                             
                                                                  
theorem sublinearCountDiscrepancy_of_stationary_fieldLaw
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    (P : PointProcess) (hMarginal : μ.map Prod.fst = (P : Measure Configuration)) :
    SublinearCountDiscrepancy P := by
  have hScale : Tendsto (fun L : ℝ => L/2) atTop atTop := by
    simpa only [div_eq_mul_inv,id_eq] using (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_mul_const
      (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)
  have ht := (normalized_discrepancyMoment_tendsto_zero q μ hStationary hq hq₂ hε hεone hFinite hD).comp hScale
  have hh := ENNReal.Tendsto.div_const ht (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ 0))
  simp only [ENNReal.zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change (discrepancyMoment q μ (L/2)/ENNReal.ofReal (L/2))/2 =
    countDiscrepancySecondMoment P 0 L/ENNReal.ofReal L
  rw [discrepancyMoment_eq_countDiscrepancy q μ hStationary P hMarginal,
    show 2*(L/2)=L by ring]
  have he : ENNReal.ofReal (L/2) * 2 = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ L/2)]
    congr 1
    ring
  rw [← he]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
    (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ 0)), mul_assoc]

theorem energyTail_le_unitEnergy (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (ε T : ℝ) : energyTail q μ ε T ≤ unitEnergy q μ ε univ := by
  rw [energyTail,unitEnergy,unitEnergy,
    horizontalEnergyMeasure_apply q μ ε _ measurableSet_Icc,
    horizontalEnergyMeasure_apply q μ ε _ measurableSet_Icc]
  apply measure_mono
  intro X hX
  exact ⟨hX.1,mem_univ _⟩

/-- The actual stationary coupling gives a linear bound on all windows of
radius at least one. Short-window packing is a separate deterministic step. -/
theorem exists_large_linear_discrepancyMoment
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → discrepancyMoment q μ L ≤ ENNReal.ofReal (C*L) := by
  obtain ⟨C,hC,hBound⟩ := exists_twoScaleBound q μ hStationary hq hq₂ hε hεone hFinite hD
  let U : ℝ := (unitEnergy q μ ε univ).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hTail (T : ℝ) (_hT : 1 ≤ T) : (energyTail q μ ε T).toReal ≤ U :=
    ENNReal.toReal_mono (unitEnergy_lt_top q μ ε hFinite univ).ne (energyTail_le_unitEnergy q μ ε T)
  refine ⟨C*(2+U),by positivity,?_⟩
  intro L hL
  have he := StationaryVarianceFromFlux.variance_le_linear hC hBound hTail hL
  rw [← ENNReal.ofReal_toReal (discrepancyMoment_lt_top q μ hStationary hq hq₂ hε hFinite hD (by linarith : 0 ≤ L)).ne]
  exact ENNReal.ofReal_le_ofReal he

/-- Every bounded interval has a finite raw count-square moment in the actual
configuration marginal, as a consequence of the stationary field coupling. -/
theorem marginal_countSquareMoment_lt_top
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    (P : PointProcess) (hMarginal : μ.map Prod.fst = (P : Measure Configuration)) (a b : ℝ) :
    (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc a b) : ℝ)^2) ∂(P : Measure Configuration)) < ⊤ := by
  have hm : Measurable (fun γ : Configuration => ENNReal.ofReal ((γ.count (Icc a b) : ℝ)^2)) :=
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).pow_const 2).ennreal_ofReal
  rw [← hMarginal,lintegral_map' hm.aemeasurable measurable_fst.aemeasurable]
  change countSquareMoment q μ (Icc a b) < ⊤
  let R : ℝ := |a|+|b|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs : Icc a b ⊆ Icc (-R) R := by
    intro x hx
    constructor <;> dsimp [R] <;> linarith [le_abs_self a,neg_abs_le a,le_abs_self b,neg_abs_le b,abs_nonneg a,abs_nonneg b,hx.1,hx.2]
  exact (countSquareMoment_mono q μ measurableSet_Icc measurableSet_Icc
    (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _) hs).trans_lt
      (countSquareMoment_center_lt_top q μ hStationary hq hq₂ hε hFinite hD hR)

/-- Linear discrepancy bound for all intervals of length at least two,
with a constant independent of the interval's location. -/
theorem exists_large_linear_countDiscrepancy
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hStationary : IsStationaryFieldLaw q μ) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hFinite : expectedFieldMeasure q μ ε (strip 1) < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)))
    (P : PointProcess) (hMarginal : μ.map Prod.fst = (P : Measure Configuration)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 2 ≤ b-a →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C*(b-a)) := by
  obtain ⟨C,hC,hBound⟩ := exists_large_linear_discrepancyMoment q μ hStationary hq hq₂ hε hεone hFinite hD
  refine ⟨C/2,by positivity,?_⟩
  intro a b hab
  have he := hBound ((b-a)/2) (by linarith)
  rw [discrepancyMoment_eq_countDiscrepancy q μ hStationary P hMarginal,
    show 2*((b-a)/2)=b-a by ring] at he
  have hs := countDiscrepancySecondMoment_translate (configuration_stationary q μ hStationary P hMarginal) a (b-a)
  rw [show a+(b-a)=b by ring] at hs
  rw [hs]
  convert he using 1
  congr 1
  ring

end
end StationaryRectangleVariance
end SineBetaDLR
end
