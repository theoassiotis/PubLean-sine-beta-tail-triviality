module

public import SineBetaDLR.EnergyStrip
public import SineBetaDLR.StationaryFieldAverages
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

private theorem axis_add_apply_zero (X : Plane) (t : ℝ) :
    (X + onAxis t) 0 = X 0 + t := rfl

private theorem time_mem_translate_strip (X : Plane) (t r : ℝ) :
    t ∈ Icc ((X + onAxis t) 0 - r) ((X + onAxis t) 0 + r) ↔ X ∈ strip r := by
  simp only [strip, mem_ofPred_eq, mem_Icc, axis_add_apply_zero]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Translating a strip integral puts the cutoff on the horizontal variable
of the new spatial point. -/
theorem lintegral_translate_strip {f : Plane → ℝ≥0∞} (hf : Measurable f) (r t : ℝ) :
    (∫⁻ X in strip r, f (X + onAxis t)) =
      ∫⁻ Y, (Icc (Y 0 - r) (Y 0 + r)).indicator (fun _ : ℝ => f Y) t := by
  let g := fun Y : Plane => (Icc (Y 0 - r) (Y 0 + r)).indicator (fun _ : ℝ => f Y) t
  have hx : Measurable (fun Y : Plane => Y 0) := (continuous_apply 0).comp
    (PiLp.continuous_ofLp 2 _) |>.measurable
  have hs : MeasurableSet {Y : Plane | t ∈ Icc (Y 0 - r) (Y 0 + r)} :=
    (measurableSet_le (hx.sub_const r) measurable_const).inter
      (measurableSet_le measurable_const (hx.add_const r))
  have hg : Measurable g := hf.indicator hs
  rw [← lintegral_indicator (measurableSet_strip r)]
  calc
    _ = ∫⁻ X, g (X + onAxis t) := by
      apply lintegral_congr
      intro X
      by_cases hX : X ∈ strip r
      · rw [indicator_of_mem hX]
        exact (indicator_of_mem ((time_mem_translate_strip X t r).mpr hX)
          (fun _ : ℝ => f (X + onAxis t))).symm
      · rw [indicator_of_notMem hX]
        exact (indicator_of_notMem (fun h => hX ((time_mem_translate_strip X t r).mp h))
          (fun _ : ℝ => f (X + onAxis t))).symm
    _ = _ := (measurePreserving_add_right (volume : Measure Plane) (onAxis t)).lintegral_comp hg

private theorem time_measure_sliding_le (r R : ℝ) (Y : Plane) :
    (volume : Measure ℝ) (Icc (Y 0 - r) (Y 0 + r) ∩ Icc (-R) R) ≤
      (strip (R + r)).indicator (fun _ : Plane => ENNReal.ofReal (2 * r)) Y := by
  by_cases hY : Y ∈ strip (R + r)
  · rw [indicator_of_mem hY]
    refine (measure_mono inter_subset_left).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  · rw [indicator_of_notMem hY]
    have he : Icc (Y 0 - r) (Y 0 + r) ∩ Icc (-R) R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, hR⟩
      exact hY ⟨by linarith [ht.2, hR.1], by linarith [ht.1, hR.2]⟩
    rw [he, measure_empty]

/-- A point can lie in a horizontally translated strip for at most twice its
radius in time, and only inside the enlarged strip. -/
theorem lintegral_time_sliding_strip_le {f : Plane → ℝ≥0∞} (hf : Measurable f) (r R : ℝ) :
    (∫⁻ t in Icc (-R) R, ∫⁻ X in strip r, f (X + onAxis t)) ≤
      ENNReal.ofReal (2 * r) * (∫⁻ X in strip (R + r), f X) := by
  simp_rw [lintegral_translate_strip hf r]
  have hpos : Measurable (fun Y : Plane => Y 0) := (continuous_apply 0).comp
    (PiLp.continuous_ofLp 2 _) |>.measurable
  have hs : MeasurableSet {z : ℝ × Plane | z.1 ∈ Icc (z.2 0 - r) (z.2 0 + r)} :=
    (measurableSet_le ((hpos.comp measurable_snd).sub_const r) measurable_fst).inter
      (measurableSet_le measurable_fst ((hpos.comp measurable_snd).add_const r))
  have hm : Measurable (fun z : ℝ × Plane =>
      (Icc (z.2 0 - r) (z.2 0 + r)).indicator (fun _ : ℝ => f z.2) z.1) :=
    (hf.comp measurable_snd).indicator hs
  rw [lintegral_lintegral_swap (μ := volume.restrict (Icc (-R) R))
    (ν := (volume : Measure Plane))
    (f := fun t Y => (Icc (Y 0 - r) (Y 0 + r)).indicator (fun _ : ℝ => f Y) t)
    hm.aemeasurable]
  rw [← lintegral_const_mul _ hf]
  rw [← lintegral_indicator (measurableSet_strip (R+r))]
  apply lintegral_mono
  intro Y
  change (∫⁻ t in Icc (-R) R, (Icc (Y 0 - r) (Y 0 + r)).indicator (fun _ : ℝ => f Y) t) ≤ _
  rw [lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Icc]
  by_cases hY : Y ∈ strip (R + r)
  · rw [indicator_of_mem hY, mul_comm (ENNReal.ofReal (2*r))]
    apply mul_le_mul_right
    simpa only [indicator_of_mem hY] using time_measure_sliding_le r R Y
  · rw [indicator_of_notMem hY]
    have hz : (volume : Measure ℝ) (Icc (Y 0 - r) (Y 0 + r) ∩ Icc (-R) R) = 0 := by
      simpa only [indicator_of_notMem hY, nonpos_iff_eq_zero] using time_measure_sliding_le r R Y
    rw [hz, mul_zero]

end

end SineBetaDLR

end
