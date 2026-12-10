module

public import SineBetaDLR.BoundaryDiscrepancy
public import SineBetaDLR.RigidityFromLinearStatistic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- Logarithmic variance profile for closed interval counts in unit-intensity units. -/
def LogarithmicCountDiscrepancy (P : PointProcess) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ≤ b →
    countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a)))

/-- The signed discrepancy of the centered closed interval of radius `r`. -/
def symmetricCountDiscrepancy (r : ℝ) (γ : Configuration) : ℝ :=
  (γ.count (Icc (-r) r) : ℝ) - 2 * r

theorem measurable_symmetricCountDiscrepancy :
    Measurable (fun p : Configuration × ℝ => symmetricCountDiscrepancy p.2 p.1) :=
  (Configuration.measurable_real_count_Icc_endpoints.comp
    (measurable_fst.prodMk (measurable_snd.neg.prodMk measurable_snd))).sub
      (measurable_snd.const_mul 2)

/-- The closed-interval moment as a real function of its nonnegative length. -/
def realCountVariance (P : PointProcess) (t : ℝ) : ℝ :=
  (countDiscrepancySecondMoment P 0 t).toReal

theorem measurable_realCountVariance (P : PointProcess) : Measurable (realCountVariance P) := by
  let D := fun p : Configuration × ℝ => (p.1.count (Icc 0 p.2) : ℝ) - p.2
  have hD : Measurable D :=
    (Configuration.measurable_real_count_Icc_endpoints.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).sub measurable_snd
  have hEq : realCountVariance P = fun t =>
      (∫⁻ γ, ENNReal.ofReal (D (γ, t) ^ 2) ∂(P : Measure Configuration)).toReal := by
    funext t
    simp only [realCountVariance, countDiscrepancySecondMoment, sub_zero, D]
  rw [hEq]
  exact ((hD.pow_const 2).ennreal_ofReal.lintegral_prod_left' (μ := (P : Measure Configuration))).ennreal_toReal

theorem realCountVariance_nonneg (P : PointProcess) (t : ℝ) : 0 ≤ realCountVariance P t :=
  ENNReal.toReal_nonneg

theorem realCountVariance_le_log {P : PointProcess} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {t : ℝ} (ht : 0 ≤ t) :
    realCountVariance P t ≤ C * Real.log (2 + t) := by
  have h := hV 0 t ht
  rw [sub_zero] at h
  have hlog : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hlog) h

private def halfOpenCountDiscrepancy (a b : ℝ) (γ : Configuration) : ℝ :=
  (γ.count (Ico a b) : ℝ) - (b - a)

private theorem measurable_halfOpenCountDiscrepancy (a b : ℝ) :
    Measurable (halfOpenCountDiscrepancy a b) :=
  ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (Configuration.measurable_count measurableSet_Ico)).sub_const _

private theorem halfOpenCountDiscrepancy_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (γ : Configuration) :
    halfOpenCountDiscrepancy a b γ + halfOpenCountDiscrepancy b c γ =
      halfOpenCountDiscrepancy a c γ := by
  have hMass : γ.measure (Ico a c) = γ.measure (Ico a b) + γ.measure (Ico b c) := by
    rw [← Ico_union_Ico_eq_Ico hab hbc, measure_union Ico_disjoint_Ico_same measurableSet_Ico]
  have hc (s t : ℝ) : γ.measure (Ico s t) = (γ.count (Ico s t) : ℝ≥0∞) :=
    γ.measure_eq_count measurableSet_Ico ((Metric.isBounded_Icc _ _).subset Ico_subset_Icc_self)
  rw [hc, hc, hc, ← Nat.cast_add] at hMass
  have hCount : γ.count (Ico a c) = γ.count (Ico a b) + γ.count (Ico b c) := by
    exact_mod_cast hMass
  unfold halfOpenCountDiscrepancy
  rw [hCount, Nat.cast_add]
  ring

private theorem halfOpenCountDiscrepancy_ae_eq_closed {P : PointProcess}
    (hI : UnitIntensity P) (a b : ℝ) :
    halfOpenCountDiscrepancy a b =ᵐ[(P : Measure Configuration)]
      fun γ => (γ.count (Icc a b) : ℝ) - (b - a) := by
  filter_upwards [ae_measure_singleton_eq_zero hI b] with γ hγ
  unfold halfOpenCountDiscrepancy Configuration.count
  rw [measure_congr (Ico_ae_eq_Icc' hγ)]

private theorem lintegral_halfOpenCountDiscrepancy_sq {P : PointProcess}
    (hI : UnitIntensity P) (a b : ℝ) :
    (∫⁻ γ, ENNReal.ofReal (halfOpenCountDiscrepancy a b γ ^ 2)
      ∂(P : Measure Configuration)) = countDiscrepancySecondMoment P a b := by
  apply lintegral_congr_ae
  filter_upwards [halfOpenCountDiscrepancy_ae_eq_closed hI a b] with γ hγ
  rw [hγ]

private theorem integrable_halfOpenCountDiscrepancy_sq {P : PointProcess}
    (hI : UnitIntensity P) {a b : ℝ} (hV : countDiscrepancySecondMoment P a b ≠ ∞) :
    Integrable (fun γ => halfOpenCountDiscrepancy a b γ ^ 2) (P : Measure Configuration) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_halfOpenCountDiscrepancy a b).pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun _ => sq_nonneg _))).mp
  rwa [lintegral_halfOpenCountDiscrepancy_sq hI]

private theorem integral_halfOpenCountDiscrepancy_sq {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (a b : ℝ) :
    (∫ γ, halfOpenCountDiscrepancy a b γ ^ 2 ∂(P : Measure Configuration)) =
      realCountVariance P (b - a) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _))
    ((measurable_halfOpenCountDiscrepancy a b).pow_const 2).aestronglyMeasurable,
    lintegral_halfOpenCountDiscrepancy_sq hI, realCountVariance]
  rw [← countDiscrepancySecondMoment_translate hS a (b - a)]
  rw [show a + (b - a) = b by ring]

theorem integral_symmetricCountDiscrepancy_sq {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (t : ℝ) :
    (∫ γ, symmetricCountDiscrepancy t γ ^ 2 ∂(P : Measure Configuration)) =
      realCountVariance P (2 * t) := by
  calc
    _ = ∫ γ, halfOpenCountDiscrepancy (-t) t γ ^ 2 ∂(P : Measure Configuration) := by
      apply integral_congr_ae
      filter_upwards [halfOpenCountDiscrepancy_ae_eq_closed hI (-t) t] with γ hγ
      rw [hγ, symmetricCountDiscrepancy, show t - -t = 2 * t by ring]
    _ = _ := by
      rw [integral_halfOpenCountDiscrepancy_sq hS hI, show t - -t = 2 * t by ring]

/-- Polarization in the two nested intervals. Their covariance is the
difference of variance profiles at the two interaction lengths. -/
theorem integral_symmetricCountDiscrepancy_mul {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hV : ∀ a b : ℝ, a ≤ b → countDiscrepancySecondMoment P a b ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ γ, symmetricCountDiscrepancy s γ * symmetricCountDiscrepancy t γ
      ∂(P : Measure Configuration)) =
      realCountVariance P (t + s) - realCountVariance P (t - s) := by
  let μ := (P : Measure Configuration)
  let D := halfOpenCountDiscrepancy
  have hNeg : -t ≤ -s := neg_le_neg hst
  have hMid : -s ≤ s := by linarith
  have hAA : Integrable (fun γ => D (-t) (-s) γ ^ 2) μ :=
    integrable_halfOpenCountDiscrepancy_sq hI (hV _ _ hNeg)
  have hAB : Integrable (fun γ => D (-t) s γ ^ 2) μ :=
    integrable_halfOpenCountDiscrepancy_sq hI (hV _ _ (hNeg.trans hMid))
  have hBC : Integrable (fun γ => D (-s) t γ ^ 2) μ :=
    integrable_halfOpenCountDiscrepancy_sq hI (hV _ _ (hMid.trans hst))
  have hCC : Integrable (fun γ => D s t γ ^ 2) μ :=
    integrable_halfOpenCountDiscrepancy_sq hI (hV _ _ hst)
  calc
    _ = ∫ γ, (D (-t) s γ ^ 2 + D (-s) t γ ^ 2 - D (-t) (-s) γ ^ 2 - D s t γ ^ 2) / 2
      ∂μ := by
      apply integral_congr_ae
      filter_upwards [halfOpenCountDiscrepancy_ae_eq_closed hI (-s) s,
        halfOpenCountDiscrepancy_ae_eq_closed hI (-t) t] with γ hγs hγt
      have hsEq : symmetricCountDiscrepancy s γ = D (-s) s γ := by
        change _ = halfOpenCountDiscrepancy (-s) s γ
        rw [hγs, symmetricCountDiscrepancy, show s - -s = 2 * s by ring]
      have htEq : symmetricCountDiscrepancy t γ = D (-t) t γ := by
        change _ = halfOpenCountDiscrepancy (-t) t γ
        rw [hγt, symmetricCountDiscrepancy, show t - -t = 2 * t by ring]
      rw [hsEq, htEq]
      simp only [D]
      rw [← halfOpenCountDiscrepancy_add hNeg hMid γ,
        ← halfOpenCountDiscrepancy_add hMid hst γ,
        ← halfOpenCountDiscrepancy_add (hNeg.trans hMid) hst γ,
        ← halfOpenCountDiscrepancy_add hNeg hMid γ]
      ring
    _ = _ := by
      have h₁ := integral_sub ((hAB.add hBC).sub hAA) hCC
      have h₂ := integral_sub (hAB.add hBC) hAA
      have h₃ := integral_add hAB hBC
      simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃
      rw [integral_div, h₁, h₂, h₃]
      simp only [D, μ, integral_halfOpenCountDiscrepancy_sq hS hI]
      rw [show s - -t = t + s by ring, show t - -s = t + s by ring,
        show -s - -t = t - s by ring]
      ring

end

end SineBetaDLR

end
