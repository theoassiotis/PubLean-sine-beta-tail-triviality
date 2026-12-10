module

public import SineBetaDLR.PeriodicElectricCompatibilityVerticalDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SineBetaDLR

noncomputable section

private theorem integrable_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-a * |y|)) := by
  have hUpper : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) (0 : ℝ)).congr_fun ?_ measurableSet_Ioi
    intro y hy
    change Real.exp (-a * y) = Real.exp (-a * |y|)
    rw [abs_of_pos hy]
  have hLower : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun ?_ measurableSet_Iic
    intro y hy
    change Real.exp (a * y) = Real.exp (-a * |y|)
    rw [abs_of_nonpos hy, neg_mul_neg]
  exact integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using hLower.union hUpper)

/-- An exponential in absolute vertical height is integrable over every
finite-width horizontal strip, in the exact planar volume. -/
theorem integrableOn_exp_vertical_strip (R : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun X : Plane => Real.exp (-a * |X 1|)) (strip R) := by
  have hpre : planeCartesian ⁻¹' strip R = Icc (-R) R ×ˢ (univ : Set ℝ) := by
    ext p
    rcases p with ⟨x, y⟩
    simp [strip, planeCartesian_fst]
  rw [← measurePreserving_planeCartesian.map_eq, planeCartesian.measurableEmbedding.integrableOn_map_iff,
    hpre, IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-R) R)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hProd := (integrable_const (μ := (volume : Measure ℝ).restrict (Icc (-R) R)) (1 : ℝ)).mul_prod
    (integrable_exp_neg_abs_mul ha)
  have heq : ((fun X : Plane => Real.exp (-a * |X 1|)) ∘ planeCartesian) =
      fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-a * |p.2|) := by
    funext p
    rcases p with ⟨x, y⟩
    simp only [Function.comp_def, planeCartesian_snd, one_mul]
  rw [heq]
  exact hProd

/-- The field norm is integrable on the far vertical tails of each strip. -/
theorem integrableOn_norm_periodicPlanarField_verticalTail {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) (R : ℝ) :
    IntegrableOn (fun X => ‖periodicPlanarField u X‖) (strip R ∩ periodicVerticalTail N) := by
  let a : ℝ := 2 * Real.pi / (N : ℝ)
  let T := strip R ∩ periodicVerticalTail N
  let μ : Measure Plane := volume.restrict T
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : Integrable (fun X : Plane => Real.exp (-a * |X 1|)) (volume.restrict (strip R)) :=
    integrableOn_exp_vertical_strip (a := a) R ha
  have hDom : Integrable (fun X : Plane => (4 * Real.pi) * Real.exp (-a * |X 1|)) μ :=
    (hf.const_mul (4 * Real.pi)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hM := measurable_periodicPlanarField_fixed u
  have hStrip : MeasurableSet (strip R) :=
    measurableSet_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable)
  change Integrable (fun X : Plane => ‖periodicPlanarField u X‖) μ
  apply hDom.mono' hM.norm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (hStrip.inter (measurableSet_periodicVerticalTail N))] with X hX
  simp only [Real.norm_of_nonneg (norm_nonneg (periodicPlanarField u X))]
  exact norm_periodicPlanarField_le_exp hN u X (exp_small_of_mem_periodicVerticalTail hN hX.2)

/-- The field square is integrable on the far vertical tails of each strip. -/
theorem integrableOn_norm_sq_periodicPlanarField_verticalTail {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) (R : ℝ) :
    IntegrableOn (fun X => ‖periodicPlanarField u X‖ ^ 2) (strip R ∩ periodicVerticalTail N) := by
  let a : ℝ := 2 * Real.pi / (N : ℝ)
  let T := strip R ∩ periodicVerticalTail N
  let μ : Measure Plane := volume.restrict T
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : Integrable (fun X : Plane => Real.exp (-(2 * a) * |X 1|)) (volume.restrict (strip R)) :=
    integrableOn_exp_vertical_strip (a := 2 * a) R (mul_pos two_pos ha)
  have hDom : Integrable (fun X : Plane => (4 * Real.pi)^2 * Real.exp (-(2 * a) * |X 1|)) μ :=
    (hf.const_mul ((4 * Real.pi)^2)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hM := measurable_periodicPlanarField_fixed u
  have hStrip : MeasurableSet (strip R) :=
    measurableSet_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable)
  change Integrable (fun X : Plane => ‖periodicPlanarField u X‖ ^ 2) μ
  apply hDom.mono' (hM.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (hStrip.inter (measurableSet_periodicVerticalTail N))] with X hX
  rw [Real.norm_of_nonneg (sq_nonneg ‖periodicPlanarField u X‖)]
  have hb := norm_periodicPlanarField_le_exp hN u X (exp_small_of_mem_periodicVerticalTail hN hX.2)
  calc
    _ ≤ (4 * Real.pi * Real.exp (-a * |X 1|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (4 * Real.pi) ^ 2 * Real.exp (-(2 * a) * |X 1|) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      rw [show -a * |X 1| + -a * |X 1| = -(2 * a) * |X 1| by ring]

end

end SineBetaDLR

end
