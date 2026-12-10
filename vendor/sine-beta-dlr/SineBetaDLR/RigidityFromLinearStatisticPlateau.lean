module

public import SineBetaDLR.RigidityFromLinearStatisticCovariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The continuous test obtained by averaging indicators of `[-s,s]`
over `a ≤ s ≤ 2a`. -/
def rigidityPlateau (a : ℝ) (x : ℝ) : ℝ :=
  max 0 (2 * a - max a |x|) / a

theorem continuous_rigidityPlateau (a : ℝ) : Continuous (rigidityPlateau a) :=
  (continuous_const.max (continuous_const.sub (continuous_const.max continuous_abs))).div_const a

theorem rigidityPlateau_eq_one {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : |x| ≤ a) :
    rigidityPlateau a x = 1 := by
  rw [rigidityPlateau, max_eq_left hx, show 2 * a - a = a by ring, max_eq_right ha.le,
    div_self ha.ne']

theorem rigidityPlateau_eq_zero {a : ℝ} {x : ℝ} (hx : 2 * a ≤ |x|) :
    rigidityPlateau a x = 0 := by
  rw [rigidityPlateau, max_eq_left (sub_nonpos.mpr (hx.trans (le_max_right _ _))), zero_div]

theorem hasCompactSupport_rigidityPlateau (a : ℝ) : HasCompactSupport (rigidityPlateau a) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(2 * a)) (b := 2 * a))
  intro x hx
  apply rigidityPlateau_eq_zero
  by_contra! h
  exact hx (abs_le.mp h.le)

theorem measurable_closedCount_symmetric :
    Measurable (fun p : Configuration × ℝ => (p.1.count (Icc (-p.2) p.2) : ℝ)) := by
  have hEq : (fun p : Configuration × ℝ => (p.1.count (Icc (-p.2) p.2) : ℝ)) =
      (fun p => symmetricCountDiscrepancy p.2 p.1 + 2 * p.2) := by
    funext p
    simp only [symmetricCountDiscrepancy, sub_add_cancel]
  rw [hEq]
  exact measurable_symmetricCountDiscrepancy.add (measurable_snd.const_mul 2)

/-- A deterministic upper bound on the counts in a bounded family of
symmetric intervals. It is independent of simplicity. -/
theorem symmetricCount_mono (γ : Configuration) {s t : ℝ} (hst : s ≤ t) :
    γ.count (Icc (-s) s) ≤ γ.count (Icc (-t) t) := by
  have hm := measure_mono (μ := γ.measure) (Icc_subset_Icc (neg_le_neg hst) hst)
  rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at hm
  exact_mod_cast hm

private theorem measurable_symmetricCount_section (γ : Configuration) :
    Measurable (fun s : ℝ => (γ.count (Icc (-s) s) : ℝ)) :=
  (show Monotone (fun s : ℝ => (γ.count (Icc (-s) s) : ℝ)) from
    fun _ _ hst => Nat.cast_le.mpr (symmetricCount_mono γ hst)).measurable

private theorem integrable_symmetricCount_plateauWindow (γ : Configuration) (a : ℝ) :
    IntegrableOn (fun s => (γ.count (Icc (-s) s) : ℝ)) (Icc a (2 * a)) := by
  have hMeas := measurable_symmetricCount_section γ
  refine (integrable_const ((γ.count (Icc (-(2 * a)) (2 * a)) : ℕ) : ℝ)).mono'
    hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
  rw [Real.norm_natCast]
  exact_mod_cast symmetricCount_mono γ hs.2

/-- The statistic centered by the corresponding Lebesgue integral. -/
def rigidityPlateauCenter (a : ℝ) : ℝ :=
  (∫ s in Icc a (2 * a), 2 * s) / a

/-- The centered radius-average of the symmetric interval discrepancy. -/
def rigidityPlateauDiscrepancy (a : ℝ) (γ : Configuration) : ℝ :=
  (∫ s in Icc a (2 * a), symmetricCountDiscrepancy s γ) / a

theorem measurable_rigidityPlateauDiscrepancy (a : ℝ) :
    Measurable (rigidityPlateauDiscrepancy a) :=
  (measurable_symmetricCountDiscrepancy.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc a (2 * a)))).measurable.div_const a

private theorem lintegral_plateauNumerator_eq_symmetricMass (a : ℝ) (γ : Configuration) :
    (∫⁻ x, ENNReal.ofReal (max 0 (2 * a - max a |x|)) ∂γ.measure) =
      ∫⁻ s in Icc a (2 * a), γ.measure (Icc (-s) s) := by
  let B : Set (ℝ × ℝ) := {p | -p.2 ≤ p.1 ∧ p.1 ≤ p.2}
  have hB : MeasurableSet B := (measurableSet_le measurable_snd.neg measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)
  let K := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hK : Measurable K := measurable_const.indicator hB
  let ν := (volume : Measure ℝ).restrict (Icc a (2 * a))
  have hFirst (x : ℝ) :
      (∫⁻ s, K (x, s) ∂ν) = ENNReal.ofReal (max 0 (2 * a - max a |x|)) := by
    have hs : (fun s => K (x, s)) = (Ici |x|).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      have hs' : (x, s) ∈ B ↔ s ∈ Ici |x| := abs_le.symm
      simp only [K, Set.indicator_apply, hs']
    have hCell : Ici |x| ∩ Icc a (2 * a) = Icc (max a |x|) (2 * a) := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]
      tauto
    rw [hs, lintegral_indicator measurableSet_Ici, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ici, hCell, Real.volume_Icc]
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  have hSecond (s : ℝ) : (∫⁻ x, K (x, s) ∂γ.measure) = γ.measure (Icc (-s) s) := by
    have hk : (fun x => K (x, s)) = (Icc (-s) s).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      rfl
    rw [hk, lintegral_indicator measurableSet_Icc, setLIntegral_one]
  simp_rw [← hFirst]
  rw [lintegral_lintegral_swap (f := fun x s => K (x, s)) hK.aemeasurable]
  simp_rw [hSecond]
  rfl

/-- The compact cutoff gives exactly the radius-averaged count discrepancy. -/
theorem integral_rigidityPlateau_sub_center (a : ℝ) (γ : Configuration) :
    (∫ x, rigidityPlateau a x ∂γ.measure) - rigidityPlateauCenter a =
      rigidityPlateauDiscrepancy a γ := by
  have hC : Measurable (fun x : ℝ => max 0 (2 * a - max a |x|)) :=
    (continuous_const.max (continuous_const.sub (continuous_const.max continuous_abs))).measurable
  have hD := measurable_symmetricCount_section γ
  have hEq : (∫ x, max 0 (2 * a - max a |x|) ∂γ.measure) =
      ∫ s in Icc a (2 * a), (γ.count (Icc (-s) s) : ℝ) := by
    have hN : (∫ x, max 0 (2 * a - max a |x|) ∂γ.measure) =
        (∫⁻ x, ENNReal.ofReal (max 0 (2 * a - max a |x|)) ∂γ.measure).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => le_max_left _ _))
        hC.aestronglyMeasurable
    have hCount : (∫ s in Icc a (2 * a), (γ.count (Icc (-s) s) : ℝ)) =
        (∫⁻ s in Icc a (2 * a), ENNReal.ofReal (γ.count (Icc (-s) s) : ℝ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _))
        hD.aestronglyMeasurable
    rw [hN, hCount, lintegral_plateauNumerator_eq_symmetricMass]
    congr 1
    apply lintegral_congr
    intro s
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), ENNReal.ofReal_natCast]
  have hLinear : Continuous (fun s : ℝ => 2 * s) := continuous_const.mul continuous_id
  unfold rigidityPlateau rigidityPlateauCenter rigidityPlateauDiscrepancy symmetricCountDiscrepancy
  rw [integral_div, hEq, integral_sub (integrable_symmetricCount_plateauWindow γ a)
    (hLinear.continuousOn.integrableOn_compact isCompact_Icc)]
  ring

end

end SineBetaDLR

end
