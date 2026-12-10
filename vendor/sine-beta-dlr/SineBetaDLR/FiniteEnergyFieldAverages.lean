module

public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.PointEnergyMeasurability
public import SineBetaDLR.SelectedCutoffBounds
public import SineBetaDLR.SlidingStripEnergy

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- The law of a configuration and a measurably chosen field on the same probability space. -/
def selectedFieldLaw (P : PointProcess) (g : Configuration → CompatibleLocalFieldCode q) :
    Measure (ConfigFieldCode q) :=
  (P : Measure Configuration).map (fun γ => (γ, g γ))

theorem selectedFieldLaw_probability (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g) :
    IsProbabilityMeasure (selectedFieldLaw q P g) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hg).aemeasurable).mpr inferInstance

theorem selectedFieldLaw_fst (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g) :
    (selectedFieldLaw q P g).map Prod.fst = (P : Measure Configuration) := by
  unfold selectedFieldLaw
  have hmap : Measurable (fun γ : Configuration => (γ, g γ)) := measurable_id.prodMk hg
  rw [Measure.map_map measurable_fst hmap]
  change (P : Measure Configuration).map id = _
  exact Measure.map_id

theorem ae_goodEnergy_selectedFieldLaw (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hD : ∀ᵐ γ ∂(P : Measure Configuration),
      DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ, X))) :
    ∀ᵐ z ∂selectedFieldLaw q P g,
      DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) :=
  (ae_map_iff (measurable_id.prodMk hg).aemeasurable
    (measurableSet_divergenceCompatible_code q)).mpr hD

theorem ae_almost_selectedFieldLaw (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hP : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hE : ∀ᵐ γ ∂(P : Measure Configuration),
      codedFieldEnergy q (γ, g γ) ≤ pointEnergy q γ + (1 : EReal)) :
    ∀ᵐ z ∂selectedFieldLaw q P g, codedFieldEnergy q z ≤ pointEnergy q z.1 + (1 : EReal) := by
  let μ := (P : Measure Configuration)
  let b := hP.mk (pointEnergy q)
  have hb : Measurable b := hP.measurable_mk
  have hh : ∀ᵐ γ ∂μ, pointEnergy q γ = b γ := hP.ae_eq_mk
  have hcomp : ∀ᵐ γ ∂μ, codedFieldEnergy q (γ, g γ) ≤ b γ + (1 : EReal) := by
    filter_upwards [hE, hh] with γ he hγ
    rwa [← hγ]
  have hc : ∀ᵐ z ∂selectedFieldLaw q P g, codedFieldEnergy q z ≤ b z.1 + (1 : EReal) :=
    (ae_map_iff (measurable_id.prodMk hg).aemeasurable
      (measurableSet_le (measurable_codedFieldEnergy q) (hb.comp measurable_fst |>.add_const _))).mpr hcomp
  have hmapped : ∀ᵐ z ∂selectedFieldLaw q P g, pointEnergy q z.1 = b z.1 := by
    have hhMap : ∀ᵐ γ ∂(selectedFieldLaw q P g).map Prod.fst, pointEnergy q γ = b γ := by
      rwa [selectedFieldLaw_fst q P hg]
    exact ae_of_ae_map (μ := selectedFieldLaw q P g)
      (p := fun γ : Configuration => pointEnergy q γ = b γ) measurable_fst.aemeasurable hhMap
  filter_upwards [hc, hmapped] with z hz he
  rwa [he]

/-- Exact compatibility is preserved by conditioning on a selected good event
and averaging actual horizontal translates. -/
theorem ae_divergenceCompatible_selectedAverage
    (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (n : ℕ) (R : ℝ) :
    ∀ᵐ z ∂(configFieldHorizontalAction q).average μ (selectedCutoffGood q n) R,
      DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) := by
  let A := configFieldHorizontalAction q
  let τ := StationaryFieldAverages.HorizontalAction.timeLaw R
  let ν := ProbabilityTheory.cond μ (selectedCutoffGood q n)
  change ∀ᵐ z ∂(τ.prod ν).map (fun p => A.act p.1 p.2), _
  rw [ae_map_iff A.measurable_act.aemeasurable (measurableSet_divergenceCompatible_code q)]
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_divergenceCompatible_code q).preimage
    A.measurable_act)).mpr
  apply Eventually.of_forall
  intro t
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := μ) (measurableSet_selectedCutoffGood q n)]
    with z hz
  exact divergenceCompatible_translateLocalFieldCode q hz.1 t

/-- At every chosen cutoff, the averaged strip energy agrees with the time
integral of the translated truncated field, up to the exact sliding-window bound. -/
theorem time_integral_selectedStripNorm_le (z : ConfigFieldCode q) (r R : ℝ) :
    (∫⁻ t in Icc (-R) R, selectedStripNorm q r ((configFieldHorizontalAction q).act t z)) ≤
      ENNReal.ofReal (2 * r) * selectedStripNorm q (R + r) z := by
  let F : Plane → Plane := fun X => codedTruncatedField q selectedFieldCutoff (z, X)
  have hFm : Measurable (fun X => ENNReal.ofReal (‖F X‖ ^ 2)) :=
    ((measurable_codedTruncatedField q selectedFieldCutoff).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const 2 |>.ennreal_ofReal
  have he (t : ℝ) : selectedStripNorm q r ((configFieldHorizontalAction q).act t z) =
      ∫⁻ X in strip r, ENNReal.ofReal (‖F (X + onAxis t)‖ ^ 2) := by
    apply lintegral_congr_ae
    have hae := truncatedField_translateLocalFieldCode_ae q z.1 z.2 selectedFieldCutoff t
    filter_upwards [ae_restrict_of_ae hae] with X hX
    exact congrArg (fun V : Plane => ENNReal.ofReal (‖V‖ ^ 2)) hX
  simp_rw [he]
  exact lintegral_time_sliding_strip_le hFm r R

private theorem limsup_stripNorm_bound (μ : Measure (ConfigFieldCode q))
    [IsProbabilityMeasure μ] {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hG : (2 : ℝ≥0∞)⁻¹ ≤ μ (selectedCutoffGood q n)) (k : ℕ) (hk : r ≤ k) :
    let R := (n : ℝ) + 1
    (∫⁻ z, selectedStripNorm q r z ∂(configFieldHorizontalAction q).average μ (selectedCutoffGood q n) R)
      ≤ ENNReal.ofReal (8 * Real.pi * r * ((k : ℝ) + 2)) *
        ∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂μ := by
  let A := configFieldHorizontalAction q
  let G := selectedCutoffGood q n
  let R := (n : ℝ) + 1
  let L := selectedCutoffRadius (n + k)
  let B := fun z => ENNReal.ofReal (selectedCutoffBudget q z)
  have hR : 0 < R := by dsimp [R]; positivity
  have hGpos : μ G ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hG)
  have hL : 0 < L := selectedCutoffRadius_pos _
  have hLR : R + r ≤ L := by
    dsimp [L, R, selectedCutoffRadius]
    push_cast
    linarith
  have hlo : L ≤ ((k : ℝ) + 2) * R := by
    dsimp [L, R, selectedCutoffRadius]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (k : ℝ) by positivity)]
  let C := ENNReal.ofReal (2 * r) * ENNReal.ofReal ((2 * L) * (2 * Real.pi))
  have hC (z : ConfigFieldCode q) (hz : z ∈ G) :
      (∫⁻ t in Icc (-R) R, selectedStripNorm q r (A.act t z)) ≤ C * B z := by
    calc
      _ ≤ ENNReal.ofReal (2 * r) * selectedStripNorm q (R + r) z :=
        time_integral_selectedStripNorm_le q z r R
      _ ≤ ENNReal.ofReal (2 * r) * selectedStripNorm q L z :=
        mul_le_mul_right (lintegral_mono_set (strip_mono hLR)) _
      _ ≤ ENNReal.ofReal (2 * r) *
        ENNReal.ofReal ((2 * L) * (2 * Real.pi) * selectedCutoffBudget q z) :=
        mul_le_mul_right (hz.2.2 (n+k) (Nat.le_add_right n k)) _
      _ = _ := by
        dsimp [C, B]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * L) * (2 * Real.pi)), ← mul_assoc]
  have hAv := A.lintegral_average_le μ (measurableSet_selectedCutoffGood q n) hGpos hR
    (measurable_selectedStripNorm q r) (fun z => C * B z) hC
  have hInv : (μ G)⁻¹ ≤ (2 : ℝ≥0∞) := by simpa using ENNReal.inv_le_inv.mpr hG
  have hDen : ENNReal.ofReal (2 * R) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hc : (ENNReal.ofReal (2 * R))⁻¹ * (2 : ℝ≥0∞) * C ≤
      ENNReal.ofReal (8 * Real.pi * r * ((k : ℝ) + 2)) := by
    have hprod : C ≤ ENNReal.ofReal (2 * R) *
        ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) := by
      dsimp [C]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left hlo (mul_nonneg Real.pi_pos.le hr)]
    have hscale : ENNReal.ofReal (8 * Real.pi * r * ((k : ℝ) + 2)) =
        (2 : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hscale]
    calc
      _ ≤ (ENNReal.ofReal (2 * R))⁻¹ * 2 * (ENNReal.ofReal (2 * R) *
          ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2))) := mul_le_mul_right hprod _
      _ = _ := by
        have h := ENNReal.inv_mul_cancel hDen ENNReal.ofReal_ne_top
        calc
          _ = ((ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal (2 * R)) * (2 *
              ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2))) := by ac_rfl
          _ = _ := by rw [h, one_mul]
  change (∫⁻ z, selectedStripNorm q r z ∂A.average μ G R) ≤ _
  apply hAv.trans
  rw [lintegral_const_mul C (measurable_selectedCutoffBudget q).ennreal_ofReal, ← mul_assoc]
  calc
    _ ≤ ((ENNReal.ofReal (2 * R))⁻¹ * 2 * C) * (∫⁻ z, B z ∂μ) := by
      gcongr
      exact Measure.restrict_le_self
    _ ≤ _ := mul_le_mul_left hc _

/-- Approximate stationary compatible couplings obtained directly from finite
process energy. The family has bounded expected fixed-cutoff energy on each
fixed strip. All bounded Borel configuration tests converge to the original law. -/
theorem exists_finiteEnergy_field_averages (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hS : IsStationary P) (hP : processEnergy q P < ⊤) :
    ∃ M : ℕ → Measure (ConfigFieldCode q),
      (∀ n, IsProbabilityMeasure (M n)) ∧
      (∀ n, ∀ᵐ z ∂M n, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X))) ∧
      (∀ r : ℝ, 0 ≤ r → ∃ K : ℝ≥0∞, K < ⊤ ∧
        ∀ n, (∫⁻ z, selectedStripNorm q r z ∂M n) ≤ K) ∧
      (∀ f : Configuration → ℝ, Measurable f → Bornology.IsBounded (range f) →
        Tendsto (fun n => ∫ z, f z.1 ∂M n) atTop (𝓝 (∫ γ, f γ ∂(P : Measure Configuration)))) ∧
      (∀ t : ℝ, ∀ f : ConfigFieldCode q → ℝ, Measurable f → Bornology.IsBounded (range f) →
        Tendsto (fun n => (∫ z, f ((configFieldHorizontalAction q).act t z) ∂M n) -
          ∫ z, f z ∂M n) atTop (𝓝 0)) := by
  obtain ⟨g, hg, hgP⟩ := exists_measurable_field_near_pointEnergy q hq hq₂ P hP
    (by norm_num : (0 : ℝ) < 1)
  let μ := selectedFieldLaw q P g
  let := selectedFieldLaw_probability q P hg
  have hm := selectedFieldLaw_fst q P hg
  have hD := ae_goodEnergy_selectedFieldLaw q P hg (hgP.mono fun _ h => h.1)
  have hw := aemeasurable_pointEnergy q hq hq₂ (P : Measure Configuration)
  have ha := ae_almost_selectedFieldLaw q P hg hw (hgP.mono fun _ h => h.2.le)
  have hG := tendsto_measure_selectedCutoffGood_of_almost q hq hq₂ P μ hm hw hP hD ha
  have hnear : ∀ᶠ n in atTop, (2 : ℝ≥0∞)⁻¹ ≤ μ (selectedCutoffGood q n) := by
    have hlt : ∀ᶠ n in atTop, (2 : ℝ≥0∞)⁻¹ < μ (selectedCutoffGood q n) :=
      hG.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
    exact hlt.mono (fun _ h => h.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let A := configFieldHorizontalAction q
  let G := fun n => selectedCutoffGood q (n+N)
  let R := fun n : ℕ => ((n+N : ℕ) : ℝ) + 1
  have hmass (n : ℕ) : (2 : ℝ≥0∞)⁻¹ ≤ μ (G n) := hN _ (Nat.le_add_left N n)
  have hGpos (n : ℕ) : μ (G n) ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le (hmass n))
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hGlim : Tendsto (fun n => μ (G n)) atTop (𝓝 1) :=
    hG.comp (tendsto_add_atTop_nat N)
  have hRlim : Tendsto R atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))).comp
      (tendsto_add_atTop_nat N)
  refine ⟨fun n => A.average μ (G n) (R n), fun n => A.average_probability μ (hGpos n) (hR n),
    ?_, ?_, ?_, ?_⟩
  · exact fun n => ae_divergenceCompatible_selectedAverage q μ (n+N) (R n)
  · intro r hr
    obtain ⟨k, hk⟩ := exists_nat_gt r
    have hb := lintegral_selectedCutoffBudget_lt_top q hq hq₂ P μ hm hw hP hD ha
    refine ⟨ENNReal.ofReal (8 * Real.pi * r * ((k : ℝ) + 2)) *
      (∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂μ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb, ?_⟩
    exact fun n => limsup_stripNorm_bound q μ hr (hmass n) k hk.le
  · intro f hf hb
    exact A.tendsto_configuration_marginal μ P hS Prod.fst measurable_fst hm (fun _ _ => rfl)
      G (fun _ => measurableSet_selectedCutoffGood q _) hGpos hGlim R hR hf hb
  · intro t f hf hb
    exact A.tendsto_average_translation_defect μ G hGpos R hR hRlim t hf hb

end

end SineBetaDLR

end
