module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace SineBetaMom

/-- Lebesgue measure in the canonical-system time coordinate. -/
noncomputable def diracTimeVolume : Measure ℝ :=
  volume.restrict (Ico 0 1)

instance : IsFiniteMeasure diracTimeVolume where
  measure_univ_lt_top := by
    rw [diracTimeVolume, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

/-- Symmetric power envelope, with the inner time carrying the earlier exponent. -/
noncomputable def diracPowerEnvelope (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - min p.1 p.2) ^ a * (1 - max p.1 p.2) ^ b

theorem measurable_diracPowerEnvelope (a b : ℝ) : Measurable (diracPowerEnvelope a b) := by
  unfold diracPowerEnvelope
  exact (measurable_const.sub (measurable_fst.min measurable_snd)).pow_const a |>.mul
    ((measurable_const.sub (measurable_fst.max measurable_snd)).pow_const b)

theorem ae_diracTimeVolume_mem : ∀ᵐ t ∂diracTimeVolume, t ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

theorem ae_diracTimeSquare_mem :
    ∀ᵐ p ∂diracTimeVolume.prod diracTimeVolume, p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem).and
    (Measure.quasiMeasurePreserving_snd.ae ae_diracTimeVolume_mem)

theorem diracPowerEnvelope_nonneg {a b : ℝ} {p : ℝ × ℝ}
    (hs : p.1 ∈ Ico (0 : ℝ) 1) (ht : p.2 ∈ Ico (0 : ℝ) 1) :
    0 ≤ diracPowerEnvelope a b p := by
  unfold diracPowerEnvelope
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (min_le_left _ _ |>.trans hs.2.le)) _)
    (Real.rpow_nonneg (sub_nonneg.mpr (max_le hs.2.le ht.2.le)) _)

theorem integrableOn_one_sub_rpow {b s : ℝ} (hb : -1 < b) (hs : s ≤ 1) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ b) (Ico s 1) := by
  have hInt := intervalIntegral.intervalIntegrable_rpow' (r := b) (a := 0) (b := 1 - s) hb
  have hRev := (hInt.comp_sub_left 1).symm
  have hEq : IntervalIntegrable (fun t : ℝ => (1 - t) ^ b) volume s 1 := by
    simpa using hRev
  unfold IntegrableOn
  rw [restrict_Ico_eq_restrict_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hEq

theorem integral_Ico_one_sub_rpow {b s : ℝ} (hb : -1 < b) (hs : s ≤ 1) :
    (∫ t in Ico s 1, (1 - t) ^ b) = (1 - s) ^ (b + 1) / (b + 1) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_comp_sub_left (fun (x : ℝ) => x ^ b) 1, sub_self, integral_rpow (Or.inl hb),
    Real.zero_rpow (by linarith : b + 1 ≠ 0), sub_zero]

private noncomputable def diracTrianglePower (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 then (1 - p.1) ^ a * (1 - p.2) ^ b else 0

private theorem measurable_diracTrianglePower (a b : ℝ) :
    Measurable (diracTrianglePower a b) := by
  unfold diracTrianglePower
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (((measurable_const.sub measurable_fst).pow_const a).mul
      ((measurable_const.sub measurable_snd).pow_const b)) measurable_const

private theorem lintegral_diracTrianglePower_fiber (a : ℝ) {b s : ℝ} (hb : -1 < b)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    (∫⁻ t, ENNReal.ofReal (diracTrianglePower a b (s,t)) ∂diracTimeVolume) =
      ENNReal.ofReal ((1-s) ^ (a+b+1) / (b+1)) := by
  have hRestrict : diracTimeVolume.restrict (Ici s) = volume.restrict (Ico s 1) := by
    rw [diracTimeVolume, Measure.restrict_restrict measurableSet_Ici]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Ico]
    exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hs.1.trans ht.1, ht.2⟩⟩
  have hNon : 0 ≤ (1-s)^a := Real.rpow_nonneg (by linarith [hs.2]) _
  have hfiber : (fun t => ENNReal.ofReal (diracTrianglePower a b (s,t))) =
      (Ici s).indicator (fun t => ENNReal.ofReal ((1-s)^a * (1-t)^b)) := by
    funext t
    by_cases hst : s ≤ t <;> simp [diracTrianglePower, hst]
  rw [hfiber, lintegral_indicator measurableSet_Ici, hRestrict]
  have hA := (integrableOn_one_sub_rpow hb hs.2.le).const_mul ((1-s)^a)
  have hNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico s 1)] fun t =>
      (1-s)^a * (1-t)^b :=
    (ae_restrict_mem measurableSet_Ico).mono fun t ht =>
      mul_nonneg hNon (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hA hNN, integral_const_mul,
    integral_Ico_one_sub_rpow hb hs.2.le, ← mul_div_assoc,
    ← Real.rpow_add (by linarith [hs.2] : 0 < 1-s)]
  congr 3
  ring

private theorem integrable_diracTrianglePower {a b : ℝ} (hb : -1 < b) (hab : -2 < a + b) :
    Integrable (diracTrianglePower a b) (diracTimeVolume.prod diracTimeVolume) := by
  have hm := measurable_diracTrianglePower a b
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hn : 0 ≤ᵐ[diracTimeVolume.prod diracTimeVolume] diracTrianglePower a b :=
    ae_diracTimeSquare_mem.mono fun p hp => by
      unfold diracTrianglePower
      split
      · exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _)
      · exact le_rfl
  rw [hasFiniteIntegral_iff_ofReal hn, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hFiber : (fun s => ∫⁻ t, ENNReal.ofReal (diracTrianglePower a b (s,t)) ∂diracTimeVolume) =ᵐ[diracTimeVolume] (fun s => ENNReal.ofReal ((1-s) ^ (a+b+1) / (b+1))) :=
    ae_diracTimeVolume_mem.mono fun _ hs => lintegral_diracTrianglePower_fiber a hb hs
  rw [lintegral_congr_ae hFiber]
  have hInt : Integrable (fun s : ℝ => (1-s) ^ (a+b+1) / (b+1)) diracTimeVolume :=
    (integrableOn_one_sub_rpow (b := a+b+1) (s := 0) (by linarith) zero_le_one).div_const _
  have hNon : 0 ≤ᵐ[diracTimeVolume] (fun s => (1-s) ^ (a+b+1) / (b+1)) :=
    ae_diracTimeVolume_mem.mono fun s hs =>
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (by linarith)
  exact (hasFiniteIntegral_iff_ofReal hNon).mp hInt.2

/-- The exact integrability conditions for our ordered triangular envelopes. -/
theorem integrable_diracPowerEnvelope {a b : ℝ} (hb : -1 < b) (hab : -2 < a+b) :
    Integrable (diracPowerEnvelope a b) (diracTimeVolume.prod diracTimeVolume) := by
  have hLower := integrable_diracTrianglePower hb hab
  have hSwap := Measure.measurePreserving_swap (μ := diracTimeVolume) (ν := diracTimeVolume)
  have hOther := hSwap.integrable_comp_of_integrable hLower
  apply (hLower.add hOther).mono' (measurable_diracPowerEnvelope a b).aestronglyMeasurable
  filter_upwards [ae_diracTimeSquare_mem] with p hp
  rw [Real.norm_of_nonneg (diracPowerEnvelope_nonneg hp.1 hp.2)]
  rcases le_total p.1 p.2 with h | h
  · simp only [diracPowerEnvelope, diracTrianglePower, min_eq_left h, max_eq_right h,
      ite_eq_left h, Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _))
    · simp
  · simp only [diracPowerEnvelope, diracTrianglePower, min_eq_right h, max_eq_left h,
      ite_eq_left h, Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    split
    · exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _))
    · simp

end SineBetaMom

end
