module

public import SineBetaTailTriviality.CriticalCollisionCutoff
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

private theorem shifted_lintegral_le (K : Set ℝ) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in K, f (x - y)) ≤ ∫⁻ y, f y := by
  calc
    _ ≤ ∫⁻ y, f (x - y) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := (Measure.measurePreserving_sub_left volume x).lintegral_comp hf

/-- The weighted two-point integral in (2.12) of arXiv:2607.22333v1. The
linear repulsion estimate is only needed where the derivative magnitude is nonzero. -/
theorem twoPointDerivativeIntegral_le (K : Set ℝ) (hK : MeasurableSet K)
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (ρ : ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, v (x - y) ≠ 0 → ρ x y ≤ C * ENNReal.ofReal |x - y|) :
    (∫⁻ x in K, ∫⁻ y in K, v (x - y) ^ 2 * ρ x y) ≤
      C * volume K * ∫⁻ t, v t ^ 2 * ENNReal.ofReal |t| := by
  let g : ℝ → ℝ≥0∞ := fun t => v t ^ 2 * ENNReal.ofReal |t|
  have hg : Measurable g := (hv.pow_const 2).mul continuous_abs.measurable.ennreal_ofReal
  have h : (∫⁻ x in K, ∫⁻ y in K, v (x - y) ^ 2 * ρ x y) ≤
      ∫⁻ _ in K, C * ∫⁻ t, g t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hK] with x hx
    calc
      _ ≤ ∫⁻ y in K, C * g (x - y) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hK] with y hy
        by_cases hz : v (x - y) = 0
        · simp [g, hz]
        · calc
            _ ≤ v (x - y) ^ 2 * (C * ENNReal.ofReal |x - y|) := by gcongr; exact hρ x hx y hy hz
            _ = _ := by unfold g; ac_rfl
      _ = C * (∫⁻ y in K, g (x - y)) :=
        lintegral_const_mul C (hg.comp (measurable_const.sub measurable_id))
      _ ≤ _ := mul_le_mul_right (shifted_lintegral_le K x hg) C
  rw [lintegral_const, Measure.restrict_apply_univ] at h
  simpa only [g, mul_assoc, mul_left_comm, mul_comm] using h

/-- If the two gaps from the marked point are at most ε, then the diameter
of the three particle locations is at most 2ε. -/
theorem three_point_diameter_le_of_two_gaps {ε x y z : ℝ} (hε : 0 ≤ ε)
    (hxy : |x - y| ≤ ε) (hxz : |x - z| ≤ ε) :
    Metric.diam ({x, y, z} : Set ℝ) ≤ 2 * ε := by
  have hCenter (w : ℝ) (hw : w ∈ ({x, y, z} : Set ℝ)) : dist x w ≤ ε := by
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · simpa using hε
    · simpa only [Real.dist_eq] using hxy
    · simpa only [Real.dist_eq] using hxz
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb
  exact (dist_triangle a x b).trans (by
    rw [dist_comm a x]
    linarith only [hCenter a ha, hCenter b hb])

/-- The three-point estimate in (2.13) of arXiv:2607.22333v1. Cubic
repulsion contributes a factor `(2 * ε)^3` on the two derivative supports. -/
theorem threePointDerivativeIntegral_le (K : Set ℝ) (hK : MeasurableSet K)
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (ρ : ℝ → ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    {ε : ℝ} (hε : 0 ≤ ε) (hvSupport : ∀ t, v t ≠ 0 → |t| ≤ ε)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, |x - y| ≤ ε → |x - z| ≤ ε →
      ρ x y z ≤ C * ENNReal.ofReal (Metric.diam ({x, y, z} : Set ℝ) ^ 3)) :
    (∫⁻ x in K, ∫⁻ y in K, ∫⁻ z in K, v (x - y) * v (x - z) * ρ x y z) ≤
      C * volume K * ENNReal.ofReal ((2 * ε) ^ 3) * (∫⁻ t, v t) ^ 2 := by
  let D := C * ENNReal.ofReal ((2 * ε) ^ 3)
  let M := ∫⁻ t, v t
  have hPoint : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      v (x - y) * v (x - z) * ρ x y z ≤ (D * v (x - y)) * v (x - z) := by
    intro x hx y hy z hz
    by_cases hxy : v (x - y) = 0
    · simp [hxy]
    by_cases hxz : v (x - z) = 0
    · simp [hxz]
    have hy' := hvSupport _ hxy
    have hz' := hvSupport _ hxz
    have hDiam := three_point_diameter_le_of_two_gaps hε hy' hz'
    have hD : ρ x y z ≤ D := by
      refine (hρ x hx y hy z hz hy' hz').trans ?_
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by gcongr)) C
    calc
      _ ≤ v (x - y) * v (x - z) * D := by gcongr
      _ = _ := by ac_rfl
  have h : (∫⁻ x in K, ∫⁻ y in K, ∫⁻ z in K, v (x - y) * v (x - z) * ρ x y z) ≤
      ∫⁻ _ in K, (D * M) * M := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hK] with x hx
    have hvx : Measurable (fun y => v (x - y)) := hv.comp (measurable_const.sub measurable_id)
    calc
      _ ≤ ∫⁻ y in K, (D * M) * v (x - y) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hK] with y hy
        calc
          _ ≤ ∫⁻ z in K, (D * v (x - y)) * v (x - z) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (μ := volume) hK] with z hz
            exact hPoint x hx y hy z hz
          _ = (D * v (x - y)) * (∫⁻ z in K, v (x - z)) := lintegral_const_mul _ hvx
          _ ≤ (D * v (x - y)) * M := by gcongr; exact shifted_lintegral_le K x hv
          _ = _ := by ac_rfl
      _ = (D * M) * (∫⁻ y in K, v (x - y)) := lintegral_const_mul _ hvx
      _ ≤ _ := by gcongr; exact shifted_lintegral_le K x hv
  rw [lintegral_const, Measure.restrict_apply_univ] at h
  simpa only [D, M, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- The absolute derivative of the checked critical logarithmic profile. -/
noncomputable def criticalProfileDerivativeMagnitude (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |deriv (criticalCollisionProfile n) t|

theorem measurable_criticalProfileDerivativeMagnitude (n : ℕ) :
    Measurable (criticalProfileDerivativeMagnitude n) :=
  ((contDiff_criticalCollisionProfile n).continuous_deriv (by simp)).abs.measurable.ennreal_ofReal

theorem criticalProfileDerivativeMagnitude_support (n : ℕ) (t : ℝ)
    (ht : criticalProfileDerivativeMagnitude n t ≠ 0) : |t| ≤ criticalCollisionOuterRadius n := by
  by_contra h
  apply ht
  rw [criticalProfileDerivativeMagnitude, criticalCollisionProfile,
    criticalLogCutoff_deriv_eq_zero_of_lt_abs (criticalCollisionInnerRadius_pos n)
      (criticalCollisionInnerRadius_lt_outer n) (lt_of_not_ge h), abs_zero, ENNReal.ofReal_zero]

private theorem two_mul_criticalCollisionOuterRadius_le_one (n : ℕ) :
    2 * criticalCollisionOuterRadius n ≤ 1 := by
  unfold criticalCollisionOuterRadius
  rw [show 2 * (Real.exp (-((n : ℝ) + 1)) / 2) = Real.exp (-((n : ℝ) + 1)) by ring]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem lintegral_criticalProfileDerivativeMagnitude_sq_weight (n : ℕ) :
    (∫⁻ t, criticalProfileDerivativeMagnitude n t ^ 2 * ENNReal.ofReal |t|) =
      ENNReal.ofReal (∫ t, |t| * deriv (criticalCollisionProfile n) t ^ 2) := by
  have hi : Integrable (fun t => |t| * deriv (criticalCollisionProfile n) t ^ 2) :=
    integrable_criticalLogCutoff_energy (criticalCollisionInnerRadius_pos n)
      (criticalCollisionInnerRadius_lt_outer n)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by positivity))]
  apply lintegral_congr
  intro t
  rw [criticalProfileDerivativeMagnitude, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs,
    ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

theorem lintegral_criticalProfileDerivativeMagnitude (n : ℕ) :
    (∫⁻ t, criticalProfileDerivativeMagnitude n t) =
      ENNReal.ofReal (∫ t, |deriv (criticalCollisionProfile n) t|) := by
  have hi : Integrable (fun t => |deriv (criticalCollisionProfile n) t|) :=
    integrable_abs_deriv_criticalLogCutoff (criticalCollisionInnerRadius_pos n)
      (criticalCollisionInnerRadius_lt_outer n)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => abs_nonneg _))]
  rfl

theorem criticalTwoPointDerivativeIntegral_le (K : Set ℝ) (hK : MeasurableSet K)
    (ρ : ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (n : ℕ)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, |x - y| ≤ 1 → ρ x y ≤ C * ENNReal.ofReal |x - y|) :
    (∫⁻ x in K, ∫⁻ y in K, criticalProfileDerivativeMagnitude n (x - y) ^ 2 * ρ x y) ≤
      C * volume K * ENNReal.ofReal (∫ t, |t| * deriv (criticalCollisionProfile n) t ^ 2) := by
  rw [← lintegral_criticalProfileDerivativeMagnitude_sq_weight]
  apply twoPointDerivativeIntegral_le K hK (measurable_criticalProfileDerivativeMagnitude n) ρ C
  intro x hx y hy hv
  apply hρ x hx y hy
  have h := two_mul_criticalCollisionOuterRadius_le_one n
  have hgap := criticalProfileDerivativeMagnitude_support n (x - y) hv
  have hε : 0 < criticalCollisionOuterRadius n :=
    (criticalCollisionInnerRadius_pos n).trans (criticalCollisionInnerRadius_lt_outer n)
  linarith

theorem criticalThreePointDerivativeIntegral_le (K : Set ℝ) (hK : MeasurableSet K)
    (ρ : ℝ → ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (n : ℕ)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, Metric.diam ({x, y, z} : Set ℝ) ≤ 1 →
      ρ x y z ≤ C * ENNReal.ofReal (Metric.diam ({x, y, z} : Set ℝ) ^ 3)) :
    (∫⁻ x in K, ∫⁻ y in K, ∫⁻ z in K,
      criticalProfileDerivativeMagnitude n (x - y) * criticalProfileDerivativeMagnitude n (x - z) *
        ρ x y z) ≤ C * volume K * ENNReal.ofReal ((2 * criticalCollisionOuterRadius n) ^ 3) *
          ENNReal.ofReal (∫ t, |deriv (criticalCollisionProfile n) t|) ^ 2 := by
  rw [← lintegral_criticalProfileDerivativeMagnitude]
  have hε : 0 ≤ criticalCollisionOuterRadius n :=
    ((criticalCollisionInnerRadius_pos n).trans (criticalCollisionInnerRadius_lt_outer n)).le
  apply threePointDerivativeIntegral_le K hK (measurable_criticalProfileDerivativeMagnitude n) ρ C hε
    (criticalProfileDerivativeMagnitude_support n)
  intro x hx y hy z hz hxy hxz
  exact hρ x hx y hy z hz ((three_point_diameter_le_of_two_gaps hε hxy hxz).trans
    (two_mul_criticalCollisionOuterRadius_le_one n))

/-- The two-point term tends to zero for the critical logarithmic profiles. -/
theorem tendsto_criticalTwoPointDerivativeIntegral_zero (K : Set ℝ) (hK : MeasurableSet K)
    (hV : volume K ≠ ⊤) (ρ : ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, |x - y| ≤ 1 → ρ x y ≤ C * ENNReal.ofReal |x - y|) :
    Tendsto (fun n => ∫⁻ x in K, ∫⁻ y in K,
      criticalProfileDerivativeMagnitude n (x - y) ^ 2 * ρ x y) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal tendsto_integral_criticalCollisionProfile_energy_zero
  have hLimit : Tendsto (fun n => C * volume K *
      ENNReal.ofReal (∫ t, |t| * deriv (criticalCollisionProfile n) t ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := C * volume K) h
      (Or.inr (ENNReal.mul_ne_top hC hV))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
    (fun _ => bot_le) (fun n => criticalTwoPointDerivativeIntegral_le K hK ρ C n hρ)

/-- The three-point term tends to zero, using the scale-independent `L¹`
bound on the critical profile derivative. -/
theorem tendsto_criticalThreePointDerivativeIntegral_zero (K : Set ℝ) (hK : MeasurableSet K)
    (hV : volume K ≠ ⊤) (ρ : ℝ → ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hρ : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, Metric.diam ({x, y, z} : Set ℝ) ≤ 1 →
      ρ x y z ≤ C * ENNReal.ofReal (Metric.diam ({x, y, z} : Set ℝ) ^ 3)) :
    Tendsto (fun n => ∫⁻ x in K, ∫⁻ y in K, ∫⁻ z in K,
      criticalProfileDerivativeMagnitude n (x - y) * criticalProfileDerivativeMagnitude n (x - z) *
        ρ x y z) atTop (𝓝 0) := by
  obtain ⟨B, hBpos, hB⟩ := exists_pos_bound_smoothTransition_deriv
  have hR : Tendsto (fun n => (2 * criticalCollisionOuterRadius n) ^ 3) atTop (𝓝 0) := by
    simpa using (tendsto_criticalCollisionOuterRadius_zero.const_mul (2 : ℝ)).pow 3
  have hMid : Tendsto (fun n => C * volume K *
      ENNReal.ofReal ((2 * criticalCollisionOuterRadius n) ^ 3)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := C * volume K) (ENNReal.tendsto_ofReal hR)
      (Or.inr (ENNReal.mul_ne_top hC hV))
  have hLimit : Tendsto (fun n => C * volume K * ENNReal.ofReal ((2 * criticalCollisionOuterRadius n) ^ 3) *
      ENNReal.ofReal (2 * B) ^ 2) atTop (𝓝 0) := by
    have hFin : ENNReal.ofReal (2 * B) ^ 2 ≠ ⊤ := by
      rw [← ENNReal.ofReal_pow (by positivity) 2]
      exact ENNReal.ofReal_ne_top
    simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * B) ^ 2) hMid (Or.inr hFin)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit (fun _ => bot_le)
  intro n
  refine (criticalThreePointDerivativeIntegral_le K hK ρ C n hρ).trans ?_
  have hL1 : ∫ t, |deriv (criticalCollisionProfile n) t| ≤ 2 * B :=
    integral_abs_deriv_criticalLogCutoff_le (criticalCollisionInnerRadius_pos n)
      (criticalCollisionInnerRadius_lt_outer n) hB
  have h := ENNReal.ofReal_le_ofReal hL1
  apply mul_le_mul_right
  rw [pow_two, pow_two]
  exact (mul_le_mul_left h _).trans (mul_le_mul_right h _)

end SineBetaTailTriviality

end
