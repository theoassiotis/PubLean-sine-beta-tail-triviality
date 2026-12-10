module

public import SineBetaDLR.EnergyCutoffOrder
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- A real lower bound controls the negative part even before measurability
of the energy is supplied. -/
theorem negative_part_lintegral_le_of_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → EReal) (B : ℝ)
    (hB : ∀ ω, (B : EReal) ≤ w ω) :
    (∫⁻ ω, (-w ω).toENNReal ∂μ) ≤ ENNReal.ofReal (-B) := by
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (-B) ∂μ := by
      apply lintegral_mono
      intro ω
      simpa using EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hB ω))
    _ = _ := by simp

theorem negative_part_lintegral_lt_top_of_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → EReal) (B : ℝ)
    (hB : ∀ ω, (B : EReal) ≤ w ω) :
    (∫⁻ ω, (-w ω).toENNReal ∂μ) < ⊤ :=
  lt_of_le_of_lt (negative_part_lintegral_le_of_lower_bound μ w B hB) ENNReal.ofReal_lt_top

theorem pointEnergy_negative_part_lintegral_lt_top (q : ℝ) (P : PointProcess)
    (B : ℝ) (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) :
    (∫⁻ γ, (-pointEnergy q γ).toENNReal ∂(P : Measure Configuration)) < ⊤ :=
  negative_part_lintegral_lt_top_of_lower_bound (P : Measure Configuration) _ B hB

/-- With a finite negative part, Definition 2.6 cannot produce `-∞` or an
indeterminate difference of two infinite integrals. -/
theorem processEnergy_gt_bot (q : ℝ) (P : PointProcess) (B : ℝ)
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) : ⊥ < processEnergy q P := by
  have hn := (pointEnergy_negative_part_lintegral_lt_top q P B hB).ne
  rw [processEnergy, ← EReal.coe_ennreal_toReal hn, sub_eq_add_neg]
  apply EReal.bot_lt_add_iff.mpr
  constructor
  · exact (EReal.bot_lt_coe 0).trans_le (EReal.coe_ennreal_nonneg _)
  · simpa only [← EReal.coe_neg] using EReal.bot_lt_coe
      (-(∫⁻ γ, (-pointEnergy q γ).toENNReal ∂(P : Measure Configuration)).toReal)

theorem processEnergy_lt_top_iff (q : ℝ) (P : PointProcess) (B : ℝ)
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) :
    processEnergy q P < ⊤ ↔
      (∫⁻ γ, (pointEnergy q γ).toENNReal ∂(P : Measure Configuration)) < ⊤ := by
  have hn := (pointEnergy_negative_part_lintegral_lt_top q P B hB).ne
  rw [processEnergy, ← EReal.coe_ennreal_toReal hn, sub_eq_add_neg,
    ← EReal.coe_neg]
  simp only [lt_top_iff_ne_top, ne_eq, EReal.add_coe_eq_top_iff,
    EReal.coe_ennreal_eq_top_iff]

private theorem shifted_positive_part_identity (x : EReal) (B : ℝ)
    (hB : (B : EReal) ≤ x) :
    (x - (B : EReal)).toENNReal + (-x).toENNReal + ENNReal.ofReal B =
      x.toENNReal + ENNReal.ofReal (-B) := by
  induction x with
  | bot => exact False.elim ((EReal.bot_lt_coe B).not_ge hB)
  | top => simp
  | coe x =>
    have hx : B ≤ x := EReal.coe_le_coe_iff.mp hB
    have hs : 0 ≤ x - B := sub_nonneg.mpr hx
    change ENNReal.ofReal (x - B) + ENNReal.ofReal (-x) + ENNReal.ofReal B =
      ENNReal.ofReal x + ENNReal.ofReal (-B)
    by_cases hB0 : 0 ≤ B
    · have hx0 : 0 ≤ x := hB0.trans hx
      rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx0), add_zero,
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hB0), add_zero,
        ← ENNReal.ofReal_add hs hB0]
      congr 1
      ring
    · have hB0' : B ≤ 0 := le_of_not_ge hB0
      by_cases hx0 : 0 ≤ x
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx0), add_zero,
          ENNReal.ofReal_of_nonpos hB0', add_zero,
          ← ENNReal.ofReal_add hx0 (neg_nonneg.mpr hB0')]
        congr 1
      · have hx0' : x ≤ 0 := le_of_not_ge hx0
        rw [ENNReal.ofReal_of_nonpos hB0', add_zero,
          ENNReal.ofReal_of_nonpos hx0', zero_add,
          ← ENNReal.ofReal_add hs (neg_nonneg.mpr hx0')]
        congr 1
        ring

private theorem signed_parts_eq_shift {p n s : ℝ≥0∞} (hn : n ≠ ⊤) (B : ℝ)
    (h : s + n + ENNReal.ofReal B = p + ENNReal.ofReal (-B)) :
    (p : EReal) - (n : EReal) = (s : EReal) + (B : EReal) := by
  have hsiff : s = ⊤ ↔ p = ⊤ := by
    have he := congrArg (fun a : ℝ≥0∞ => a = ⊤) h
    simpa [ENNReal.add_eq_top, hn] using he
  by_cases hp : p = ⊤
  · have hs := hsiff.mpr hp
    rw [hp, hs, ← EReal.coe_ennreal_toReal hn]
    simp
  · have hs : s ≠ ⊤ := mt hsiff.mp hp
    rw [← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn,
      ← EReal.coe_ennreal_toReal hs, ← EReal.coe_sub, ← EReal.coe_add]
    apply EReal.coe_eq_coe_iff.mpr
    have ht := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hs hn,
      ENNReal.toReal_add hp ENNReal.ofReal_ne_top] at ht
    by_cases hB : 0 ≤ B
    · rw [ENNReal.toReal_ofReal hB, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hB),
        ENNReal.toReal_zero] at ht
      linarith
    · have hB' : B ≤ 0 := le_of_not_ge hB
      rw [ENNReal.ofReal_of_nonpos hB', ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hB')] at ht
      linarith

/-- The signed definition equals the nonnegative shifted expectation. The
measurability hypothesis is explicit and the formula also covers `+∞`. -/
theorem signed_lintegral_eq_shift_of_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → EReal) (B : ℝ)
    (hw : AEMeasurable w μ) (hB : ∀ ω, (B : EReal) ≤ w ω) :
    ((∫⁻ ω, (w ω).toENNReal ∂μ) : EReal) -
        ((∫⁻ ω, (-w ω).toENNReal ∂μ) : EReal) =
      ((∫⁻ ω, (w ω - (B : EReal)).toENNReal ∂μ) : EReal) + (B : EReal) := by
  apply signed_parts_eq_shift
    (negative_part_lintegral_lt_top_of_lower_bound μ w B hB).ne B
  have hi := congrArg (fun f : Ω → ℝ≥0∞ => ∫⁻ ω, f ω ∂μ)
    (funext (fun ω => shifted_positive_part_identity (w ω) B (hB ω)))
  have hs : AEMeasurable (fun ω => (w ω - (B : EReal)).toENNReal) μ :=
    (hw.sub_const _).ereal_toENNReal
  have hn : AEMeasurable (fun ω => (-w ω).toENNReal) μ := hw.neg.ereal_toENNReal
  have hsn : AEMeasurable (fun ω => (w ω - (B : EReal)).toENNReal + (-w ω).toENNReal) μ :=
    hs.add hn
  rw [lintegral_add_left' hsn _,
    lintegral_add_left' hs _,
    lintegral_add_left' hw.ereal_toENNReal _] at hi
  simpa using hi

theorem processEnergy_eq_shifted_lintegral (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) :
    processEnergy q P =
      ((∫⁻ γ, (pointEnergy q γ - (B : EReal)).toENNReal
        ∂(P : Measure Configuration)) : EReal) + (B : EReal) :=
  signed_lintegral_eq_shift_of_lower_bound (P : Measure Configuration) _ B hw hB

theorem processEnergy_lt_top_iff_shifted_lintegral_lt_top (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) :
    processEnergy q P < ⊤ ↔
      (∫⁻ γ, (pointEnergy q γ - (B : EReal)).toENNReal
        ∂(P : Measure Configuration)) < ⊤ := by
  rw [processEnergy_eq_shifted_lintegral q P B hw hB]
  simp only [lt_top_iff_ne_top, ne_eq, EReal.add_coe_eq_top_iff,
    EReal.coe_ennreal_eq_top_iff]

theorem le_processEnergy_of_lower_bound (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) : (B : EReal) ≤ processEnergy q P := by
  rw [processEnergy_eq_shifted_lintegral q P B hw hB]
  simpa only [add_zero, zero_add, add_comm] using add_le_add_right
    (EReal.coe_ennreal_nonneg
      (∫⁻ γ, (pointEnergy q γ - (B : EReal)).toENNReal ∂(P : Measure Configuration)))
    (B : EReal)

private theorem ofReal_abs_eq_parts (x : ℝ) :
    ENNReal.ofReal |x| = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), add_zero]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', ENNReal.ofReal_of_nonpos hx', zero_add]

private theorem ofReal_abs_toReal_le_parts (x : EReal) :
    ENNReal.ofReal |x.toReal| ≤ x.toENNReal + (-x).toENNReal := by
  induction x with
  | bot => simp
  | top => simp
  | coe x => simpa using (ofReal_abs_eq_parts x).le

/-- Finite positive and negative parts make the real representative integrable.
The statement does not silently identify infinite values with their `toReal`. -/
theorem integrable_toReal_of_parts_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → EReal) (hw : AEMeasurable w μ)
    (hp : (∫⁻ ω, (w ω).toENNReal ∂μ) < ⊤)
    (hn : (∫⁻ ω, (-w ω).toENNReal ∂μ) < ⊤) :
    Integrable (fun ω => (w ω).toReal) μ := by
  refine ⟨hw.ereal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hle : (∫⁻ ω, ENNReal.ofReal |(w ω).toReal| ∂μ) ≤
      (∫⁻ ω, (w ω).toENNReal ∂μ) + (∫⁻ ω, (-w ω).toENNReal ∂μ) := by
    calc
      _ ≤ ∫⁻ ω, (w ω).toENNReal + (-w ω).toENNReal ∂μ :=
        lintegral_mono (fun ω => ofReal_abs_toReal_le_parts (w ω))
      _ = _ := lintegral_add_left' hw.ereal_toENNReal _
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hp, hn⟩)

/-- A finite signed process energy has almost surely finite point energies,
provided their measurability is independently supplied. -/
theorem pointEnergy_ae_eq_coe_toReal (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) (hf : processEnergy q P < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), ((pointEnergy q γ).toReal : EReal) = pointEnergy q γ := by
  have hp := (processEnergy_lt_top_iff q P B hB).mp hf
  filter_upwards [ae_lt_top' hw.ereal_toENNReal hp.ne] with γ hγ
  apply EReal.coe_toReal (EReal.toENNReal_ne_top_iff.mp hγ.ne)
  exact ne_of_gt ((EReal.bot_lt_coe B).trans_le (hB γ))

theorem integrable_pointEnergy_toReal (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) (hf : processEnergy q P < ⊤) :
    Integrable (fun γ => (pointEnergy q γ).toReal) (P : Measure Configuration) :=
  integrable_toReal_of_parts_finite (P : Measure Configuration) _ hw
    ((processEnergy_lt_top_iff q P B hB).mp hf)
    (pointEnergy_negative_part_lintegral_lt_top q P B hB)

/-- For finite energy, Definition 2.6 agrees with the ordinary expectation of
the almost surely real point energy. -/
theorem processEnergy_eq_integral_toReal (q : ℝ) (P : PointProcess) (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) (hf : processEnergy q P < ⊤) :
    processEnergy q P =
      (((∫ γ, (pointEnergy q γ).toReal ∂(P : Measure Configuration)) : ℝ) : EReal) := by
  have hp := ((processEnergy_lt_top_iff q P B hB).mp hf).ne
  have hn := (pointEnergy_negative_part_lintegral_lt_top q P B hB).ne
  have hae := pointEnergy_ae_eq_coe_toReal q P B hw hB hf
  have hepos : (∫⁻ γ, ENNReal.ofReal (pointEnergy q γ).toReal ∂(P : Measure Configuration)) =
      ∫⁻ γ, (pointEnergy q γ).toENNReal ∂(P : Measure Configuration) := by
    apply lintegral_congr_ae
    filter_upwards [hae] with γ hγ
    exact congrArg EReal.toENNReal hγ
  have heneg : (∫⁻ γ, ENNReal.ofReal (-(pointEnergy q γ).toReal) ∂(P : Measure Configuration)) =
      ∫⁻ γ, (-pointEnergy q γ).toENNReal ∂(P : Measure Configuration) := by
    apply lintegral_congr_ae
    filter_upwards [hae] with γ hγ
    simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal] using congrArg
      (fun e : EReal => (-e).toENNReal) hγ
  have hi := integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (integrable_pointEnergy_toReal q P B hw hB hf)
  rw [hepos, heneg] at hi
  rw [hi, processEnergy, ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn,
    ← EReal.coe_sub]

/-- The conditional planar comparison supplies the lower-bound premise. No
measurability claim about point energy is imported by this specialization. -/
theorem processEnergy_gt_bot_of_planarCutoffComparison (q : ℝ) (P : PointProcess) (C : ℝ)
    (h : ∀ (γ : Configuration) (E : Plane → Plane), LocallyLq q E →
      DivergenceCompatible γ E → PlanarCutoffComparison γ E C) :
    ⊥ < processEnergy q P :=
  processEnergy_gt_bot q P (electricCutoffLowerBound C)
    (fun γ => pointEnergy_ge_of_planarCutoffComparison q γ C (h γ))

end
end SineBetaDLR
end
