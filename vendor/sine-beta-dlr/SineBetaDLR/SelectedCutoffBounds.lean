module

public import SineBetaDLR.MeasurableFieldEnergy
public import SineBetaDLR.MeasurableDivergence
public import SineBetaDLR.StationaryFieldAverages

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

def selectedFieldCutoff : ℝ := 1 / 4

def selectedCutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 2

theorem selectedCutoffRadius_pos (n : ℕ) : 0 < selectedCutoffRadius n := by
  unfold selectedCutoffRadius
  positivity

theorem tendsto_selectedCutoffRadius : Tendsto selectedCutoffRadius atTop atTop :=
  tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem eventually_raw_strip_bound {γ : Configuration} {E : Plane → Plane}
    {ε A : ℝ} (hA : 0 ≤ A)
    (h : cutoffEnergy γ E ε < ((A + Real.log ε : ℝ) : EReal)) :
    ∀ᶠ R : ℝ in atTop,
      (∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)) ≤
        ENNReal.ofReal ((2 * R) * (2 * Real.pi) * A) := by
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop (0 : ℝ)] with R hR hr
  let d := (2 * R) * (2 * Real.pi)
  let I := ∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : ENNReal.ofReal d⁻¹ * I ≤ ENNReal.ofReal A := by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    apply (EReal.addLECancellable_coe (Real.log ε)).add_le_add_iff_right.mp
    have he : stripEnergy γ E ε R =
        ((ENNReal.ofReal d⁻¹ * I : ℝ≥0∞) : EReal) + (Real.log ε : EReal) := by
      unfold stripEnergy
      rw [show d⁻¹ = (2 * R)⁻¹ * (2 * Real.pi)⁻¹ from mul_inv _ _]
    rw [← he]
    apply hR.le.trans_eq
    rw [EReal.coe_ennreal_ofReal, max_eq_left hA, ← EReal.coe_add]
  have hInv : ENNReal.ofReal d * ENNReal.ofReal d⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one]
  change I ≤ _
  calc
    I = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * I) := by rw [← mul_assoc, hInv, one_mul]
    _ ≤ ENNReal.ofReal d * ENNReal.ofReal A := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hd.le]

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

def selectedStripNorm (R : ℝ) (z : ConfigFieldCode q) : ℝ≥0∞ :=
  ∫⁻ X in strip R, ENNReal.ofReal (‖codedTruncatedField q selectedFieldCutoff (z, X)‖ ^ 2)

theorem measurable_selectedStripNorm (R : ℝ) : Measurable (selectedStripNorm q R) :=
  ((measurable_codedTruncatedField q selectedFieldCutoff).norm.pow_const 2).ennreal_ofReal
    |>.lintegral_prod_right' (ν := (volume : Measure Plane).restrict (strip R))

/-- A total Borel budget, nonnegative even on codes with infinite cutoff. On
finite cutoffs its unclipped expression is already at least one. -/
def selectedCutoffBudget (z : ConfigFieldCode q) : ℝ :=
  max ((codedCutoffEnergy q selectedFieldCutoff z).toReal - Real.log selectedFieldCutoff + 1) 0

theorem measurable_selectedCutoffBudget : Measurable (selectedCutoffBudget q) :=
  (((measurable_codedCutoffEnergy q selectedFieldCutoff).ereal_toReal.sub_const _).add_const _).max
    measurable_const

theorem selectedCutoffBudget_nonneg (z : ConfigFieldCode q) : 0 ≤ selectedCutoffBudget q z :=
  le_max_right _ _

theorem eventually_selectedStripNorm_le {z : ConfigFieldCode q}
    (hf : codedCutoffEnergy q selectedFieldCutoff z < ⊤) :
    ∀ᶠ n : ℕ in atTop, selectedStripNorm q (selectedCutoffRadius n) z ≤
      ENNReal.ofReal ((2 * selectedCutoffRadius n) * (2 * Real.pi) * selectedCutoffBudget q z) := by
  have hlog : (Real.log selectedFieldCutoff : EReal) ≤ codedCutoffEnergy q selectedFieldCutoff z := by
    rw [codedCutoffEnergy_eq_cutoffEnergy]
    exact log_le_cutoffEnergy _ _ _
  have hb := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlog)
  have hcoe := EReal.coe_toReal hf.ne hb
  have hupper : codedCutoffEnergy q selectedFieldCutoff z <
      ((selectedCutoffBudget q z + Real.log selectedFieldCutoff : ℝ) : EReal) := by
    rw [← hcoe, EReal.coe_lt_coe_iff]
    have hm := le_max_left
      ((codedCutoffEnergy q selectedFieldCutoff z).toReal - Real.log selectedFieldCutoff + 1) 0
    change _ < max _ 0 + _
    linarith
  rw [codedCutoffEnergy_eq_cutoffEnergy] at hupper
  exact tendsto_selectedCutoffRadius.eventually
    (eventually_raw_strip_bound (selectedCutoffBudget_nonneg q z) hupper)

/-- Increasing Borel events on which one bound applies at every subsequent
integer radius. In particular it applies uniformly at radius `n+2` on `G_n`. -/
def selectedCutoffGood (n : ℕ) : Set (ConfigFieldCode q) :=
  {z | DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ∧
    codedCutoffEnergy q selectedFieldCutoff z < ⊤ ∧
    ∀ m : ℕ, n ≤ m → selectedStripNorm q (selectedCutoffRadius m) z ≤
      ENNReal.ofReal ((2 * selectedCutoffRadius m) * (2 * Real.pi) * selectedCutoffBudget q z)}

theorem measurableSet_selectedCutoffGood (n : ℕ) : MeasurableSet (selectedCutoffGood q n) := by
  have he : selectedCutoffGood q n =
      {z | DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X))} ∩
      {z | codedCutoffEnergy q selectedFieldCutoff z < ⊤} ∩
      ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        {z | selectedStripNorm q (selectedCutoffRadius m) z ≤
          ENNReal.ofReal ((2 * selectedCutoffRadius m) * (2 * Real.pi) * selectedCutoffBudget q z)} := by
    ext z
    simp [selectedCutoffGood, and_assoc]
  rw [he]
  apply ((measurableSet_divergenceCompatible_code q).inter
    (measurableSet_lt (measurable_codedCutoffEnergy q selectedFieldCutoff) measurable_const)).inter
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_selectedStripNorm q (selectedCutoffRadius m))
      ((measurable_const.mul (measurable_selectedCutoffBudget q)).ennreal_ofReal)

theorem selectedCutoffGood_mono : Monotone (selectedCutoffGood q) := by
  intro n m hnm z hz
  exact ⟨hz.1, hz.2.1, fun l hml => hz.2.2 l (hnm.trans hml)⟩

theorem selectedCutoffGood_raw_bound {n : ℕ} {z : ConfigFieldCode q}
    (hz : z ∈ selectedCutoffGood q n) :
    selectedStripNorm q (selectedCutoffRadius n) z ≤
      ENNReal.ofReal ((2 * selectedCutoffRadius n) * (2 * Real.pi) * selectedCutoffBudget q z) :=
  hz.2.2 n le_rfl

/-- The radius-normalized form matches the budget used by horizontal strip
averaging after the factor `2π` is restored. -/
theorem selectedCutoffGood_normalized_bound {n : ℕ} {z : ConfigFieldCode q}
    (hz : z ∈ selectedCutoffGood q n) :
    (ENNReal.ofReal (2 * selectedCutoffRadius n))⁻¹ *
        selectedStripNorm q (selectedCutoffRadius n) z ≤
      ENNReal.ofReal ((2 * Real.pi) * selectedCutoffBudget q z) := by
  have hr : 0 < 2 * selectedCutoffRadius n := mul_pos (by norm_num) (selectedCutoffRadius_pos n)
  have he : ENNReal.ofReal ((2 * selectedCutoffRadius n) * (2 * Real.pi) * selectedCutoffBudget q z) =
      ENNReal.ofReal (2 * selectedCutoffRadius n) *
        ENNReal.ofReal ((2 * Real.pi) * selectedCutoffBudget q z) := by
    rw [mul_assoc, ENNReal.ofReal_mul hr.le]
  calc
    _ ≤ (ENNReal.ofReal (2 * selectedCutoffRadius n))⁻¹ *
        ENNReal.ofReal ((2 * selectedCutoffRadius n) * (2 * Real.pi) * selectedCutoffBudget q z) := by
      gcongr
      exact selectedCutoffGood_raw_bound q hz
    _ = _ := by
      rw [he, ← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, one_mul]

theorem tendsto_measure_selectedCutoffGood (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hf : ∀ᵐ z ∂μ, codedCutoffEnergy q selectedFieldCutoff z < ⊤) :
    Tendsto (fun n => μ (selectedCutoffGood q n)) atTop (𝓝 1) := by
  have hall : ∀ᵐ z ∂μ, z ∈ ⋃ n, selectedCutoffGood q n := by
    filter_upwards [hD, hf] with z hzD hzf
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_selectedStripNorm_le q hzf)
    exact mem_iUnion.mpr ⟨N, hzD, hzf, hN⟩
  have hu : μ (⋃ n, selectedCutoffGood q n) = 1 := by
    apply le_antisymm (prob_le_one)
    have hm : (univ : Set (ConfigFieldCode q)) ≤ᵐ[μ] ⋃ n, selectedCutoffGood q n :=
      hall.mono (fun _ h _ => h)
    simpa using measure_mono_ae hm
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (selectedCutoffGood_mono q)
  change Tendsto (fun n => μ (selectedCutoffGood q n)) atTop (𝓝 (μ (⋃ n, selectedCutoffGood q n))) at ht
  rwa [hu] at ht

theorem eventually_half_le_measure_selectedCutoffGood (μ : Measure (ConfigFieldCode q))
    [IsProbabilityMeasure μ]
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hf : ∀ᵐ z ∂μ, codedCutoffEnergy q selectedFieldCutoff z < ⊤) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ≥0∞)⁻¹ ≤ μ (selectedCutoffGood q n) := by
  have hlim := tendsto_measure_selectedCutoffGood q μ hD hf
  have he : ∀ᶠ n : ℕ in atTop, (2 : ℝ≥0∞)⁻¹ < μ (selectedCutoffGood q n) :=
    hlim (Ioi_mem_nhds (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
  exact he.mono (fun _ h => h.le)

private theorem codedCutoffEnergy_selected_le_fieldEnergy_add_one
    {z : ConfigFieldCode q} (hq : 1 ≤ q) (hq₂ : q < 2)
    (hD : DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X))) :
    codedCutoffEnergy q selectedFieldCutoff z ≤ codedFieldEnergy q z + (1 : EReal) := by
  have hL := locallyLq_borelLocalFieldRepresentative q z.2
  have he := isFieldEnergy_codedFieldEnergy q hq hq₂ hD
  have hc : VanishingCutoffComparison
      (cutoffEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2, X))) (fun η => 4 * η) := by
    intro α η hα hαη _ _
    exact hD.cutoffEnergy_le_add hL hq hq₂ hα hαη
  have hb := hc.sub_error_le_liminf (η := selectedFieldCutoff)
    (by norm_num [selectedFieldCutoff]) (by norm_num [selectedFieldCutoff])
  rw [he.liminf_eq] at hb
  have hε : 4 * selectedFieldCutoff = 1 := by norm_num [selectedFieldCutoff]
  rw [hε] at hb
  rw [codedCutoffEnergy_eq_cutoffEnergy]
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot (1 : ℝ)))
    (Or.inl (EReal.coe_ne_top (1 : ℝ)))).mp hb

theorem ae_selectedCutoffEnergy_lt_top_of_almost (hq : 1 ≤ q) (hq₂ : q < 2)
    (μ : Measure (ConfigFieldCode q))
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hAlmost : ∀ᵐ z ∂μ, codedFieldEnergy q z ≤ pointEnergy q z.1 + (1 : EReal))
    (hPoint : ∀ᵐ z ∂μ, pointEnergy q z.1 < ⊤) :
    ∀ᵐ z ∂μ, codedCutoffEnergy q selectedFieldCutoff z < ⊤ := by
  filter_upwards [hD, hAlmost, hPoint] with z hzD hzA hzP
  have he : codedFieldEnergy q z < ⊤ := hzA.trans_lt
    (EReal.add_lt_top hzP.ne (EReal.coe_ne_top (1 : ℝ)))
  exact (codedCutoffEnergy_selected_le_fieldEnergy_add_one q hq hq₂ hzD).trans_lt
    (EReal.add_lt_top he.ne (EReal.coe_ne_top (1 : ℝ)))

/-- An almost minimizing selected field has an integrable nonnegative
fixed-cutoff budget whenever the configuration law has finite process energy.
Point-energy measurability is supplied explicitly. -/
theorem integrable_selectedCutoffBudget (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hLaw : μ.map Prod.fst = (P : Measure Configuration))
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hP : processEnergy q P < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hAlmost : ∀ᵐ z ∂μ, codedFieldEnergy q z ≤ pointEnergy q z.1 + (1 : EReal)) :
    Integrable (selectedCutoffBudget q) μ := by
  have hB := pointEnergy_ge_electricCutoffLowerBound hq hq₂
  have hiP := integrable_pointEnergy_toReal q P (electricCutoffLowerBound 4) hw hB hP
  have hiMap : Integrable (fun γ => (pointEnergy q γ).toReal) (μ.map Prod.fst) := by
    rw [hLaw]
    exact hiP
  have hi : Integrable (fun z : ConfigFieldCode q => (pointEnergy q z.1).toReal) μ :=
    hiMap.comp_measurable measurable_fst
  have haP := pointEnergy_ae_eq_coe_toReal q P (electricCutoffLowerBound 4) hw hB hP
  have haMap : ∀ᵐ γ ∂μ.map Prod.fst, ((pointEnergy q γ).toReal : EReal) = pointEnergy q γ := by
    rw [hLaw]
    exact haP
  have ha : ∀ᵐ z ∂μ, ((pointEnergy q z.1).toReal : EReal) = pointEnergy q z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable haMap
  have hdom : Integrable (fun z : ConfigFieldCode q =>
      max ((pointEnergy q z.1).toReal + (3 - Real.log selectedFieldCutoff)) 0) μ :=
    (hi.add (integrable_const (3 - Real.log selectedFieldCutoff))).pos_part
  apply hdom.mono' (measurable_selectedCutoffBudget q).aestronglyMeasurable
  filter_upwards [hD, hAlmost, ha] with z hzD hzA hzR
  have hc := (codedCutoffEnergy_selected_le_fieldEnergy_add_one q hq hq₂ hzD).trans
    (add_le_add hzA (le_refl (1 : EReal)))
  rw [← hzR] at hc
  have hupper : codedCutoffEnergy q selectedFieldCutoff z ≤
      (((pointEnergy q z.1).toReal + 2 : ℝ) : EReal) := by
    have he : ((((pointEnergy q z.1).toReal + 1) + 1 : ℝ) : EReal) =
        ((pointEnergy q z.1).toReal : EReal) + 1 + 1 := by
      rw [EReal.coe_add, EReal.coe_add]
      rfl
    rw [← he] at hc
    convert hc using 1
    congr 1
    ring
  have hlog : (Real.log selectedFieldCutoff : EReal) ≤ codedCutoffEnergy q selectedFieldCutoff z := by
    rw [codedCutoffEnergy_eq_cutoffEnergy]
    exact log_le_cutoffEnergy _ _ _
  have hreal := EReal.toReal_le_toReal hupper
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le hlog)) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hreal
  rw [Real.norm_eq_abs, abs_of_nonneg (selectedCutoffBudget_nonneg q z)]
  apply max_le_max _ le_rfl
  linarith

theorem lintegral_selectedCutoffBudget_lt_top (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hLaw : μ.map Prod.fst = (P : Measure Configuration))
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hP : processEnergy q P < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hAlmost : ∀ᵐ z ∂μ, codedFieldEnergy q z ≤ pointEnergy q z.1 + (1 : EReal)) :
    (∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂μ) < ⊤ := by
  have hi := integrable_selectedCutoffBudget q hq hq₂ P μ hLaw hw hP hD hAlmost
  have hf := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  simpa only [Real.norm_eq_abs, abs_of_nonneg (selectedCutoffBudget_nonneg q _)] using hf

/-- All good-event probability conclusions apply directly to an almost
minimizing selected law with finite process energy. -/
theorem tendsto_measure_selectedCutoffGood_of_almost (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (μ : Measure (ConfigFieldCode q)) [IsProbabilityMeasure μ]
    (hLaw : μ.map Prod.fst = (P : Measure Configuration))
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hP : processEnergy q P < ⊤)
    (hD : ∀ᵐ z ∂μ, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
    (hAlmost : ∀ᵐ z ∂μ, codedFieldEnergy q z ≤ pointEnergy q z.1 + (1 : EReal)) :
    Tendsto (fun n => μ (selectedCutoffGood q n)) atTop (𝓝 1) := by
  have haP := pointEnergy_ae_eq_coe_toReal q P (electricCutoffLowerBound 4) hw
    (pointEnergy_ge_electricCutoffLowerBound hq hq₂) hP
  have hp : ∀ᵐ γ ∂(P : Measure Configuration), pointEnergy q γ < ⊤ :=
    haP.mono (fun γ hγ => by rw [← hγ]; exact EReal.coe_lt_top _)
  have hpMap : ∀ᵐ γ ∂μ.map Prod.fst, pointEnergy q γ < ⊤ := by rw [hLaw]; exact hp
  apply tendsto_measure_selectedCutoffGood q μ hD
  exact ae_selectedCutoffEnergy_lt_top_of_almost q hq hq₂ μ hD hAlmost
    (ae_of_ae_map measurable_fst.aemeasurable hpMap)

end
end SineBetaDLR
end
