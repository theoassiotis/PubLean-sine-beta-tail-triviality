module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace SineBetaTailTriviality

/-- The logarithmic coordinate between the inner and outer cutoff radii. -/
noncomputable def collisionLogArgument (δ ε t : ℝ) : ℝ :=
  (Real.log t - Real.log δ) / Real.log (ε / δ)

/-- Smooth logarithmic cutoff with plateau radius `δ` and outer radius `ε`.
This uses the explicit smooth transition as the choice of χ in Lemma 2.1,
arXiv:2607.22333v1. The real logarithm is even away from zero. -/
noncomputable def criticalLogCutoff (δ ε t : ℝ) : ℝ :=
  if t = 0 then 1 else 1 - Real.smoothTransition (collisionLogArgument δ ε t)

theorem log_collisionRatio_pos {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    0 < Real.log (ε / δ) :=
  Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using hδε))

theorem criticalLogCutoff_even (δ ε : ℝ) : Function.Even (criticalLogCutoff δ ε) := by
  intro t
  simp [criticalLogCutoff, collisionLogArgument, Real.log_neg_eq_log]

theorem criticalLogCutoff_nonneg (δ ε t : ℝ) : 0 ≤ criticalLogCutoff δ ε t := by
  by_cases ht : t = 0
  · simp [criticalLogCutoff, ht]
  · simpa [criticalLogCutoff, ht] using sub_nonneg.mpr
      (Real.smoothTransition.le_one (collisionLogArgument δ ε t))

theorem criticalLogCutoff_le_one (δ ε t : ℝ) : criticalLogCutoff δ ε t ≤ 1 := by
  by_cases ht : t = 0
  · simp [criticalLogCutoff, ht]
  · simpa [criticalLogCutoff, ht] using sub_le_self (1 : ℝ)
      (Real.smoothTransition.nonneg (collisionLogArgument δ ε t))

theorem criticalLogCutoff_eq_one {δ ε t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (ht : |t| ≤ δ) : criticalLogCutoff δ ε t = 1 := by
  by_cases ht₀ : t = 0
  · simp [criticalLogCutoff, ht₀]
  have hArg : collisionLogArgument δ ε t ≤ 0 := by
    unfold collisionLogArgument
    apply div_nonpos_of_nonpos_of_nonneg _ (log_collisionRatio_pos hδ hδε).le
    rw [← Real.log_abs t]
    exact sub_nonpos.mpr (Real.log_le_log (abs_pos.mpr ht₀) ht)
  simp [criticalLogCutoff, ht₀, Real.smoothTransition.zero_of_nonpos hArg]

theorem criticalLogCutoff_eq_zero {δ ε t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (ht : ε ≤ |t|) : criticalLogCutoff δ ε t = 0 := by
  have hε : 0 < ε := hδ.trans hδε
  have ht₀ : t ≠ 0 := abs_pos.mp (hε.trans_le ht)
  have hArg : 1 ≤ collisionLogArgument δ ε t := by
    unfold collisionLogArgument
    apply (le_div_iff₀ (log_collisionRatio_pos hδ hδε)).2
    rw [one_mul, Real.log_div hε.ne' hδ.ne', ← Real.log_abs t]
    exact sub_le_sub_right (Real.log_le_log hε ht) _
  simp [criticalLogCutoff, ht₀, Real.smoothTransition.one_of_one_le hArg]

private theorem smoothTransition_smooth :
    ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem contDiff_criticalLogCutoff {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ContDiff ℝ ∞ (criticalLogCutoff δ ε) := by
  apply contDiff_iff_contDiffAt.2
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with y hy
    exact criticalLogCutoff_eq_one hδ hδε (abs_lt.mpr hy).le
  · have hArg : ContDiffAt ℝ ∞ (collisionLogArgument δ ε) t :=
      ((Real.contDiffAt_log.2 ht).sub contDiffAt_const).div_const _
    have hBase : ContDiffAt ℝ ∞
        (fun x => 1 - Real.smoothTransition (collisionLogArgument δ ε x)) t :=
      contDiffAt_const.sub (smoothTransition_smooth.contDiffAt.comp t hArg)
    apply hBase.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht] with x hx
    simp [criticalLogCutoff, hx]

theorem hasCompactSupport_criticalLogCutoff {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    HasCompactSupport (criticalLogCutoff δ ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε))
  intro t ht
  exact abs_le.mp (le_of_lt (lt_of_not_ge fun h => ht (criticalLogCutoff_eq_zero hδ hδε h)))

theorem criticalLogCutoff_deriv_of_ne {δ ε t : ℝ} (ht : t ≠ 0) :
    deriv (criticalLogCutoff δ ε) t =
      -(deriv Real.smoothTransition (collisionLogArgument δ ε t) *
        (t⁻¹ / Real.log (ε / δ))) := by
  have hArg : HasDerivAt (collisionLogArgument δ ε) (t⁻¹ / Real.log (ε / δ)) t :=
    ((Real.hasDerivAt_log ht).sub_const _).div_const _
  have hOuter := (smoothTransition_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := collisionLogArgument δ ε t)
  have hBase := (hOuter.comp t hArg).const_sub 1
  apply HasDerivAt.deriv
  apply hBase.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with x hx
  simp [criticalLogCutoff, hx]

theorem criticalLogCutoff_deriv_eq_zero_of_abs_lt {δ ε t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (ht : |t| < δ) : deriv (criticalLogCutoff δ ε) t = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const ht] with x hx
  exact criticalLogCutoff_eq_one hδ hδε hx.le

theorem criticalLogCutoff_deriv_eq_zero_of_lt_abs {δ ε t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (ht : ε < |t|) : deriv (criticalLogCutoff δ ε) t = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt ht] with x hx
  exact criticalLogCutoff_eq_zero hδ hδε hx.le

theorem criticalLogCutoff_deriv_eq_zero_off_annulus {δ ε t : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (ht : |t| ∉ Icc δ ε) :
    deriv (criticalLogCutoff δ ε) t = 0 := by
  by_cases h : |t| < δ
  · exact criticalLogCutoff_deriv_eq_zero_of_abs_lt hδ hδε h
  · exact criticalLogCutoff_deriv_eq_zero_of_lt_abs hδ hδε
      (lt_of_not_ge fun h' => ht ⟨le_of_not_gt h, h'⟩)

theorem exists_pos_bound_smoothTransition_deriv :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hzero (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
      deriv Real.smoothTransition t = 0 := by
    by_cases h : t < 0
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    · have h' : 1 < t := lt_of_not_ge fun ht' => ht ⟨le_of_not_gt h, ht'⟩
      apply HasDerivAt.deriv
      apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h'] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
  have hS : HasCompactSupport (deriv Real.smoothTransition) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    intro t ht
    by_contra ht'
    exact ht (hzero t ht')
  have hC : Continuous (deriv Real.smoothTransition) :=
    smoothTransition_smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuous hC
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun t => ?_⟩
  simpa only [Real.norm_eq_abs] using (hM t).trans (le_max_right _ _)

theorem abs_criticalLogCutoff_deriv_le {δ ε t C : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) (ht : t ≠ 0) :
    |deriv (criticalLogCutoff δ ε) t| ≤ C / (Real.log (ε / δ) * |t|) := by
  rw [criticalLogCutoff_deriv_of_ne ht, abs_neg, abs_mul, abs_div, abs_inv,
    abs_of_pos (log_collisionRatio_pos hδ hδε)]
  calc
    _ ≤ C * (|t|⁻¹ / Real.log (ε / δ)) := mul_le_mul_of_nonneg_right
      (hC _) (div_nonneg (inv_nonneg.mpr (abs_nonneg _)) (log_collisionRatio_pos hδ hδε).le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]

/-- The radial inverse-length profile supported on the transition annulus. -/
noncomputable def collisionAnnulusInverse (δ ε t : ℝ) : ℝ :=
  (Icc δ ε).indicator (fun s : ℝ => s⁻¹) |t|

theorem integrable_collisionAnnulusInverse {δ ε : ℝ} (hδ : 0 < δ) :
    Integrable (collisionAnnulusInverse δ ε) := by
  let S : Set ℝ := {t | |t| ∈ Icc δ ε}
  have hSClosed : IsClosed S := isClosed_Icc.preimage continuous_abs
  have hSCompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSClosed fun _ ht => abs_le.mp ht.2
  have hInv : ContinuousOn (fun t : ℝ => |t|⁻¹) S :=
    continuous_abs.continuousOn.inv₀ fun _ ht => (hδ.trans_le ht.1).ne'
  have hEq : collisionAnnulusInverse δ ε = S.indicator (fun t : ℝ => |t|⁻¹) := by
    funext t
    by_cases ht : |t| ∈ Icc δ ε
    · rw [collisionAnnulusInverse, indicator_of_mem ht,
        indicator_of_mem (show t ∈ S from ht)]
    · rw [collisionAnnulusInverse, indicator_of_notMem ht,
        indicator_of_notMem (show t ∉ S from ht)]
  rw [hEq]
  exact (hInv.integrableOn_compact hSCompact).integrable_indicator hSClosed.measurableSet

/-- The logarithmic integral that is decisive at β = 1. -/
theorem integral_collisionAnnulusInverse {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    (∫ t, collisionAnnulusInverse δ ε t) = 2 * Real.log (ε / δ) := by
  show (∫ t, (Icc δ ε).indicator (fun s : ℝ => s⁻¹) |t|) = _
  rw [integral_comp_abs, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδε.le,
      integral_inv_of_pos hδ (hδ.trans hδε)]
  · exact fun _ ht => hδ.trans_le ht.1

theorem integrable_criticalLogCutoff_mass {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    Integrable (fun t => |t| * criticalLogCutoff δ ε t ^ 2) := by
  have hCont := (contDiff_criticalLogCutoff hδ hδε).continuous
  have hSupport : HasCompactSupport (fun t => |t| * criticalLogCutoff δ ε t ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε))
    intro t ht
    apply abs_le.mp
    by_contra hn
    exact ht (by simp [criticalLogCutoff_eq_zero hδ hδε (lt_of_not_ge hn).le])
  exact (continuous_abs.mul (hCont.pow 2)).integrable_of_hasCompactSupport hSupport

theorem integral_criticalLogCutoff_mass_le {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    (∫ t, |t| * criticalLogCutoff δ ε t ^ 2) ≤ 2 * ε ^ 2 := by
  have hε : 0 < ε := hδ.trans hδε
  let g : ℝ → ℝ := (Icc (-ε) ε).indicator (fun _ => ε)
  have hInt : Integrable g :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hComp (t : ℝ) : |t| * criticalLogCutoff δ ε t ^ 2 ≤ g t := by
    by_cases ht : |t| ≤ ε
    · have hSq : criticalLogCutoff δ ε t ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (criticalLogCutoff_nonneg δ ε t)
          (criticalLogCutoff_le_one δ ε t) 2
      calc
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hSq (abs_nonneg _)
        _ ≤ _ := by simpa [g, indicator_of_mem (show t ∈ Icc (-ε) ε from abs_le.mp ht)] using ht
    · have hz := criticalLogCutoff_eq_zero hδ hδε (lt_of_not_ge ht).le
      have hg : g t = 0 := indicator_of_notMem (fun ht' => ht (abs_le.mpr ht')) _
      rw [hz,hg]
      simp
  calc
    _ ≤ ∫ t, g t := integral_mono (integrable_criticalLogCutoff_mass hδ hδε) hInt hComp
    _ = _ := by
      unfold g
      rw [integral_indicator_const ε measurableSet_Icc, smul_eq_mul, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ ε - -ε)]
      ring

theorem integrable_criticalLogCutoff_energy {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    Integrable (fun t => |t| * deriv (criticalLogCutoff δ ε) t ^ 2) := by
  have hCont := (contDiff_criticalLogCutoff hδ hδε).continuous_deriv (by simp)
  have hSupport : HasCompactSupport (fun t => |t| * deriv (criticalLogCutoff δ ε) t ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε))
    intro t ht
    apply abs_le.mp
    by_contra hn
    exact ht (by simp [criticalLogCutoff_deriv_eq_zero_of_lt_abs hδ hδε (lt_of_not_ge hn)])
  exact (continuous_abs.mul (hCont.pow 2)).integrable_of_hasCompactSupport hSupport

/-- The critical derivative integral is bounded by a constant divided by
the width of the transition in logarithmic coordinates. -/
theorem integral_criticalLogCutoff_energy_le {δ ε C : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C) :
    (∫ t, |t| * deriv (criticalLogCutoff δ ε) t ^ 2) ≤
      2 * C ^ 2 / Real.log (ε / δ) := by
  let L := Real.log (ε / δ)
  have hL : 0 < L := log_collisionRatio_pos hδ hδε
  have hPoint (t : ℝ) :
      |t| * deriv (criticalLogCutoff δ ε) t ^ 2 ≤
        (C / L) ^ 2 * collisionAnnulusInverse δ ε t := by
    by_cases ht : |t| ∈ Icc δ ε
    · have hPos : 0 < |t| := hδ.trans_le ht.1
      have ht₀ := abs_pos.mp hPos
      have hd := abs_criticalLogCutoff_deriv_le hδ hδε hC ht₀
      have hsq : deriv (criticalLogCutoff δ ε) t ^ 2 ≤ (C / (L * |t|)) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [collisionAnnulusInverse, indicator_of_mem ht]
      calc
        _ ≤ |t| * (C / (L * |t|)) ^ 2 := mul_le_mul_of_nonneg_left hsq hPos.le
        _ = _ := by field_simp [hL.ne', hPos.ne']
    · simp [collisionAnnulusInverse, ht, criticalLogCutoff_deriv_eq_zero_off_annulus hδ hδε ht]
  calc
    _ ≤ ∫ t, (C / L) ^ 2 * collisionAnnulusInverse δ ε t :=
      integral_mono (integrable_criticalLogCutoff_energy hδ hδε)
        ((integrable_collisionAnnulusInverse hδ).const_mul _) hPoint
    _ = _ := by
      rw [integral_const_mul, integral_collisionAnnulusInverse hδ hδε]
      change (C / L) ^ 2 * (2 * L) = 2 * C ^ 2 / L
      field_simp [hL.ne']

theorem integrable_abs_deriv_criticalLogCutoff {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    Integrable (fun t => |deriv (criticalLogCutoff δ ε) t|) := by
  have hCont := (contDiff_criticalLogCutoff hδ hδε).continuous_deriv (by simp)
  have hSupport : HasCompactSupport (fun t => |deriv (criticalLogCutoff δ ε) t|) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε))
    intro t ht
    apply abs_le.mp
    by_contra hn
    exact ht (by simp [criticalLogCutoff_deriv_eq_zero_of_lt_abs hδ hδε (lt_of_not_ge hn)])
  exact hCont.abs.integrable_of_hasCompactSupport hSupport

/-- The smooth transition also has a scale-independent L¹ derivative bound,
useful when two difference coordinates occur in the three-point integral. -/
theorem integral_abs_deriv_criticalLogCutoff_le {δ ε C : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C) :
    (∫ t, |deriv (criticalLogCutoff δ ε) t|) ≤ 2 * C := by
  let L := Real.log (ε / δ)
  have hL : 0 < L := log_collisionRatio_pos hδ hδε
  have hPoint (t : ℝ) :
      |deriv (criticalLogCutoff δ ε) t| ≤ (C / L) * collisionAnnulusInverse δ ε t := by
    by_cases ht : |t| ∈ Icc δ ε
    · have ht₀ := abs_pos.mp (hδ.trans_le ht.1)
      rw [collisionAnnulusInverse, indicator_of_mem ht]
      calc
        _ ≤ C / (L * |t|) := abs_criticalLogCutoff_deriv_le hδ hδε hC ht₀
        _ = (C / L) * |t|⁻¹ := by
          rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
          ring
    · simp [collisionAnnulusInverse, ht, criticalLogCutoff_deriv_eq_zero_off_annulus hδ hδε ht]
  calc
    _ ≤ ∫ t, (C / L) * collisionAnnulusInverse δ ε t :=
      integral_mono (integrable_abs_deriv_criticalLogCutoff hδ hδε)
        ((integrable_collisionAnnulusInverse hδ).const_mul _) hPoint
    _ = _ := by
      rw [integral_const_mul, integral_collisionAnnulusInverse hδ hδε]
      change (C / L) * (2 * L) = 2 * C
      field_simp [hL.ne']

/-- The two radii from the paper's logarithmic profile at scale
`exp (-2 * (n+1))`. -/
noncomputable def criticalCollisionInnerRadius (n : ℕ) : ℝ :=
  Real.exp (-2 * ((n : ℝ) + 1)) / 2

noncomputable def criticalCollisionOuterRadius (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) + 1)) / 2

noncomputable def criticalCollisionProfile (n : ℕ) : ℝ → ℝ :=
  criticalLogCutoff (criticalCollisionInnerRadius n) (criticalCollisionOuterRadius n)

theorem criticalCollisionInnerRadius_pos (n : ℕ) : 0 < criticalCollisionInnerRadius n :=
  div_pos (Real.exp_pos _) (by norm_num)

theorem criticalCollisionInnerRadius_lt_outer (n : ℕ) :
    criticalCollisionInnerRadius n < criticalCollisionOuterRadius n := by
  unfold criticalCollisionInnerRadius criticalCollisionOuterRadius
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.exp_lt_exp.mpr
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  linarith

theorem log_criticalCollisionRadiusRatio (n : ℕ) :
    Real.log (criticalCollisionOuterRadius n / criticalCollisionInnerRadius n) = (n : ℝ) + 1 := by
  unfold criticalCollisionInnerRadius criticalCollisionOuterRadius
  have h (a b : ℝ) : (a / 2) / (b / 2) = a / b := by ring
  rw [h, ← Real.exp_sub, Real.log_exp]
  ring

private theorem tendsto_criticalCollisionNumerator :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem tendsto_criticalCollisionOuterRadius_zero :
    Tendsto criticalCollisionOuterRadius atTop (𝓝 0) := by
  have hNeg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_criticalCollisionNumerator
  have h := (Real.tendsto_exp_atBot.comp hNeg).div_const (2 : ℝ)
  change Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1)) / 2) atTop (𝓝 0)
  simpa only [zero_div, Function.comp_def] using h

theorem contDiff_criticalCollisionProfile (n : ℕ) : ContDiff ℝ ∞ (criticalCollisionProfile n) :=
  contDiff_criticalLogCutoff (criticalCollisionInnerRadius_pos n)
    (criticalCollisionInnerRadius_lt_outer n)

theorem criticalCollisionProfile_plateau {n : ℕ} {t : ℝ} (ht : |t| ≤ criticalCollisionInnerRadius n) :
    criticalCollisionProfile n t = 1 :=
  criticalLogCutoff_eq_one (criticalCollisionInnerRadius_pos n)
    (criticalCollisionInnerRadius_lt_outer n) ht

theorem criticalCollisionProfile_zero {n : ℕ} {t : ℝ} (ht : criticalCollisionOuterRadius n ≤ |t|) :
    criticalCollisionProfile n t = 0 :=
  criticalLogCutoff_eq_zero (criticalCollisionInnerRadius_pos n)
    (criticalCollisionInnerRadius_lt_outer n) ht

theorem tendsto_integral_criticalCollisionProfile_mass_zero :
    Tendsto (fun n => ∫ t, |t| * criticalCollisionProfile n t ^ 2) atTop (𝓝 0) := by
  have hMaj : Tendsto (fun n => 2 * criticalCollisionOuterRadius n ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_criticalCollisionOuterRadius_zero.pow 2).const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMaj
    (fun _ => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun n => integral_criticalLogCutoff_mass_le (criticalCollisionInnerRadius_pos n)
      (criticalCollisionInnerRadius_lt_outer n))

theorem tendsto_integral_criticalCollisionProfile_energy_zero :
    Tendsto (fun n => ∫ t, |t| * deriv (criticalCollisionProfile n) t ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_pos_bound_smoothTransition_deriv
  have hMaj : Tendsto (fun n : ℕ => 2 * C ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_criticalCollisionNumerator).const_mul (2 * C ^ 2)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMaj
    (fun _ => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  intro n
  have h := integral_criticalLogCutoff_energy_le (criticalCollisionInnerRadius_pos n)
    (criticalCollisionInnerRadius_lt_outer n) hC
  rw [log_criticalCollisionRadiusRatio n] at h
  exact h

end SineBetaTailTriviality

end
