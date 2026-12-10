module

public import SineBetaTailTriviality.LocalizedTranslation
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SineBetaTailTriviality

/-- The explicit almost everywhere derivative of the trapezoidal cutoff. -/
noncomputable def cutoffDerivative (R x : ℝ) : ℝ :=
  if x ∈ Ioo (-2 * R) (-R) then 1 / R
  else if x ∈ Ioo R (2 * R) then -(1 / R) else 0

theorem measurable_cutoffDerivative (R : ℝ) : Measurable (cutoffDerivative R) := by
  unfold cutoffDerivative
  exact Measurable.ite measurableSet_Ioo measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

theorem cutoff_eq_affine_left {R x : ℝ} (hR : 0 < R)
    (hx : x ∈ Icc (-2 * R) (-R)) : cutoff R x = 2 + x / R := by
  have hx0 : x / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hR.le
  have hlo : -2 ≤ x / R := (le_div_iff₀ hR).2 (by linarith [hx.1])
  have hhi : x / R ≤ -1 := (div_le_iff₀ hR).2 (by linarith [hx.2])
  simp only [cutoff, unitCutoff, abs_of_nonpos hx0]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem cutoff_eq_affine_right {R x : ℝ} (hR : 0 < R)
    (hx : x ∈ Icc R (2 * R)) : cutoff R x = 2 - x / R := by
  have hx0 : 0 ≤ x / R := div_nonneg (by linarith [hx.1]) hR.le
  have hlo : 1 ≤ x / R := (le_div_iff₀ hR).2 (by linarith [hx.1])
  have hhi : x / R ≤ 2 := (div_le_iff₀ hR).2 hx.2
  simp only [cutoff, unitCutoff, abs_of_nonneg hx0]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem abs_cutoffDerivative_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |cutoffDerivative R x| ≤ 1 / R := by
  unfold cutoffDerivative
  split_ifs <;> simp [abs_of_pos hR, hR.le]

/-- Classical differentiation is valid away from the four corners. -/
theorem hasDerivAt_cutoff {R x : ℝ} (hR : 0 < R)
    (h₁ : x ≠ -2 * R) (h₂ : x ≠ -R) (h₃ : x ≠ R) (h₄ : x ≠ 2 * R) :
    HasDerivAt (cutoff R) (cutoffDerivative R x) x := by
  by_cases ha : x < -2 * R
  · have hd : cutoffDerivative R x = 0 := by
      simp only [cutoffDerivative, mem_Ioo]
      rw [ite_eq_right (by rintro ⟨h, _⟩; linarith), ite_eq_right (by rintro ⟨h, _⟩; linarith)]
    rw [hd]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with y hy
    exact cutoff_eq_zero hR (by have := neg_le_abs y; change y < -2 * R at hy; linarith)
  · have ha : -2 * R < x := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm h₁)
    by_cases hb : x < -R
    · have hd : cutoffDerivative R x = 1 / R := by
        unfold cutoffDerivative
        rw [ite_eq_left ⟨ha, hb⟩]
      rw [hd]
      have hh : HasDerivAt (fun y : ℝ => 2 + y / R) (1 / R) x := by
        exact ((hasDerivAt_id x).div_const R).const_add 2
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ha hb] with y hy
      exact cutoff_eq_affine_left hR ⟨hy.1.le, hy.2.le⟩
    · have hb : -R < x := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm h₂)
      by_cases hc : x < R
      · have hd : cutoffDerivative R x = 0 := by
          simp only [cutoffDerivative, mem_Ioo]
          rw [ite_eq_right (by rintro ⟨_, h⟩; linarith), ite_eq_right (by rintro ⟨h, _⟩; linarith)]
        rw [hd]
        apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hb hc] with y hy
        exact cutoff_eq_one hR (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      · have hc : R < x := lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm h₃)
        by_cases hd : x < 2 * R
        · have he : cutoffDerivative R x = -(1 / R) := by
            simp only [cutoffDerivative, mem_Ioo]
            rw [ite_eq_right (by rintro ⟨_, h⟩; linarith), ite_eq_left ⟨hc, hd⟩]
          rw [he]
          have hh : HasDerivAt (fun y : ℝ => 2 - y / R) (-(1 / R)) x := by
            exact ((hasDerivAt_id x).div_const R).const_sub 2
          apply hh.congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds hc hd] with y hy
          exact cutoff_eq_affine_right hR ⟨hy.1.le, hy.2.le⟩
        · have hd : 2 * R < x := lt_of_le_of_ne (le_of_not_gt hd) (Ne.symm h₄)
          have he : cutoffDerivative R x = 0 := by
            simp only [cutoffDerivative, mem_Ioo]
            rw [ite_eq_right (by rintro ⟨_, h⟩; linarith), ite_eq_right (by rintro ⟨_, h⟩; linarith)]
          rw [he]
          apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hd] with y hy
          exact cutoff_eq_zero hR ((by change 2 * R < y at hy; linarith : 2 * R ≤ y).trans (le_abs_self y))

/-- The explicit derivative agrees with the classical derivative almost everywhere. -/
theorem ae_hasDerivAt_cutoff {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x : ℝ, HasDerivAt (cutoff R) (cutoffDerivative R x) x := by
  filter_upwards [volume.ae_ne (-2 * R), volume.ae_ne (-R),
    volume.ae_ne R, volume.ae_ne (2 * R)] with x h₁ h₂ h₃ h₄
  exact hasDerivAt_cutoff hR h₁ h₂ h₃ h₄

private theorem sq_cutoffDerivative_eq {R : ℝ} (_hR : 0 < R) : (fun x => (cutoffDerivative R x) ^ 2) =
    (fun x => (Ioo (-2 * R) (-R)).indicator (fun _ => (1 / R) ^ 2) x +
      (Ioo R (2 * R)).indicator (fun _ => (1 / R) ^ 2) x) := by
  funext x
  by_cases hl : x ∈ Ioo (-2 * R) (-R)
  · have hr : x ∉ Ioo R (2 * R) := by
      rintro ⟨hr, _⟩; linarith [hl.2]
    simp only [cutoffDerivative, ite_eq_left hl, indicator_of_mem hl, indicator_of_notMem hr,
      add_zero]
  · by_cases hr : x ∈ Ioo R (2 * R)
    · simp only [cutoffDerivative, ite_eq_right hl, ite_eq_left hr, indicator_of_notMem hl,
        indicator_of_mem hr, zero_add, neg_sq]
    · simp only [cutoffDerivative, ite_eq_right hl, ite_eq_right hr, indicator_of_notMem hl,
        indicator_of_notMem hr, zero_pow (by decide : 2 ≠ 0), add_zero]

theorem integrable_sq_cutoffDerivative {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : ℝ => (cutoffDerivative R x) ^ 2) := by
  rw [sq_cutoffDerivative_eq hR]
  have hi (a b : ℝ) : Integrable ((Ioo a b).indicator (fun _ : ℝ => (1 / R) ^ 2)) := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (by simp)
  exact (hi _ _).add (hi _ _)

/-- Equation (7), with its exact constant. -/
theorem integral_sq_cutoffDerivative {R : ℝ} (hR : 0 < R) :
    ∫ x : ℝ, (cutoffDerivative R x) ^ 2 = 2 / R := by
  have heq := sq_cutoffDerivative_eq hR
  have hi (a b : ℝ) : Integrable ((Ioo a b).indicator (fun _ : ℝ => (1 / R) ^ 2)) := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (by simp)
  rw [heq, integral_add (hi _ _) (hi _ _)]
  simp only [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul,
    measureReal_def, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ -R - -2 * R),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R - R)]
  field_simp
  ring

/-- Nonnegative-integral form of the exact derivative estimate. -/
theorem lintegral_sq_cutoffDerivative {R : ℝ} (hR : 0 < R) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((cutoffDerivative R x) ^ 2)) =
      ENNReal.ofReal (2 / R) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_cutoffDerivative hR)
    (Eventually.of_forall (fun x => sq_nonneg (cutoffDerivative R x))),
    integral_sq_cutoffDerivative hR]

/-- The squared homogeneous real `H^{1/2}` seminorm, without a normalization constant. -/
noncomputable def halfSobolevEnergy (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal ((f x - f y) ^ 2 / (x - y) ^ 2)

private theorem lintegral_div_pos {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, f (x / R)) = ENNReal.ofReal R * ∫⁻ x : ℝ, f x := by
  simp_rw [div_eq_mul_inv, mul_comm _ R⁻¹]
  rw [← (measurableEmbedding_mulLeft₀ (inv_ne_zero hR.ne')).lintegral_map,
    Real.map_volume_mul_left (inv_ne_zero hR.ne'), lintegral_smul_measure]
  simp [abs_of_pos hR]

/-- The critical homogeneous seminorm is invariant under dilation. -/
theorem halfSobolevEnergy_scale {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    halfSobolevEnergy (fun x => f (x / R)) = halfSobolevEnergy f := by
  have heq (x y : ℝ) :
      ENNReal.ofReal ((f (x / R) - f (y / R)) ^ 2 / (x - y) ^ 2) =
        ENNReal.ofReal (1 / R ^ 2) *
          ENNReal.ofReal ((f (x / R) - f (y / R)) ^ 2 / (x / R - y / R) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← sub_div, div_pow]
    by_cases hxy : x = y
    · simp [hxy]
    · field_simp
  unfold halfSobolevEnergy
  simp_rw [heq]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hy (x : ℝ) := lintegral_div_pos hR
    (fun y => ENNReal.ofReal ((f (x / R) - f y) ^ 2 / (x / R - y) ^ 2))
  simp_rw [hy]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_div_pos hR (fun x => ∫⁻ y : ℝ,
      ENNReal.ofReal ((f x - f y) ^ 2 / (x - y) ^ 2))]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hcancel : 1 / R ^ 2 * R * R = 1 := by field_simp
  rw [hcancel, ENNReal.ofReal_one, one_mul]

/-- The cutoff seminorm is the unit-cutoff seminorm at every positive scale. -/
theorem halfSobolevEnergy_cutoff {R : ℝ} (hR : 0 < R) :
    halfSobolevEnergy (cutoff R) = halfSobolevEnergy unitCutoff :=
  halfSobolevEnergy_scale hR unitCutoff

/-- The bounded and Lipschitz estimates combine into an integrable difference kernel. -/
theorem unitCutoff_difference_quotient_le (x y : ℝ) :
    (unitCutoff x - unitCutoff y) ^ 2 / (x - y) ^ 2 ≤
      2 * (1 + (x - y) ^ 2)⁻¹ := by
  have hu : |unitCutoff x - unitCutoff y| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [unitCutoff_nonneg x, unitCutoff_nonneg y,
      unitCutoff_le_one x, unitCutoff_le_one y]
  have hv : |unitCutoff x - unitCutoff y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      lipschitz_unitCutoff.dist_le_mul x y
  have hu' : (unitCutoff x - unitCutoff y) ^ 2 ≤ 1 := by
    simpa only [one_pow] using sq_le_sq.mpr (show |unitCutoff x - unitCutoff y| ≤ |(1 : ℝ)| by simpa using hu)
  have hv' := sq_le_sq.mpr hv
  by_cases hxy : x = y
  · subst y
    simp
  · have ht : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ ht (by positivity : 0 < 1 + (x - y) ^ 2)).2
    have hm := mul_le_mul_of_nonneg_right hu' (sq_nonneg (x - y))
    nlinarith

private noncomputable def cutoffMajorant (x y : ℝ) : ℝ≥0∞ :=
  (Icc (-2 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) x *
    ENNReal.ofReal (2 * (1 + (x - y) ^ 2)⁻¹)

private theorem measurable_cutoffMajorant :
    Measurable (fun p : ℝ × ℝ => cutoffMajorant p.1 p.2) := by
  unfold cutoffMajorant
  exact ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul (by fun_prop)

private theorem cutoff_kernel_le_majorant (x y : ℝ) :
    ENNReal.ofReal ((unitCutoff x - unitCutoff y) ^ 2 / (x - y) ^ 2) ≤
      cutoffMajorant x y + cutoffMajorant y x := by
  have hk := ENNReal.ofReal_le_ofReal (unitCutoff_difference_quotient_le x y)
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact hk.trans (by simp only [cutoffMajorant, indicator_of_mem hx, one_mul]; exact le_self_add)
  · by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · apply hk.trans
      simp only [cutoffMajorant, indicator_of_notMem hx, zero_mul, zero_add,
        indicator_of_mem hy, one_mul]
      rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    · have hzero (z : ℝ) (hz : z ∉ Icc (-2 : ℝ) 2) : unitCutoff z = 0 := by
        apply unitCutoff_eq_zero
        by_contra hn
        exact hz (abs_le.mp (le_of_lt (lt_of_not_ge hn)))
      simp [hzero x hx, hzero y hy]

private theorem lintegral_cutoffMajorant :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant x y) =
      ENNReal.ofReal (2 * Real.pi) * volume (Icc (-2 : ℝ) 2) := by
  have hk : (∫⁻ t : ℝ, ENNReal.ofReal (2 * (1 + t ^ 2)⁻¹)) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_sq.const_mul 2) (Eventually.of_forall (by intro t; positivity)),
      integral_const_mul, integral_univ_inv_one_add_sq]
  have hi (x : ℝ) : (∫⁻ y : ℝ, cutoffMajorant x y) =
      (Icc (-2 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) x := by
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · simp only [cutoffMajorant, indicator_of_mem hx, one_mul]
      rw [lintegral_sub_left_eq_self (fun t : ℝ => ENNReal.ofReal (2 * (1 + t ^ 2)⁻¹)) x, hk]
    · simp [cutoffMajorant, hx]
  simp_rw [hi]
  exact lintegral_indicator_const measurableSet_Icc _

/-- A concrete uniform upper bound for the critical homogeneous seminorm. -/
theorem halfSobolevEnergy_unitCutoff_le :
    halfSobolevEnergy unitCutoff ≤ ENNReal.ofReal (16 * Real.pi) := by
  have hbound : halfSobolevEnergy unitCutoff ≤
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant x y) +
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant y x) := by
    unfold halfSobolevEnergy
    calc
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant x y + cutoffMajorant y x :=
        lintegral_mono (fun x => lintegral_mono (cutoff_kernel_le_majorant x))
      _ = _ := by
        have hm (x : ℝ) : Measurable (cutoffMajorant x) :=
          measurable_cutoffMajorant.comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_add_left (hm _)]
        exact lintegral_add_left (measurable_cutoffMajorant.lintegral_prod_right' (ν := volume)) _
  have hswap : (∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant y x) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, cutoffMajorant x y :=
    (lintegral_lintegral_swap measurable_cutoffMajorant.aemeasurable).symm
  rw [hswap, lintegral_cutoffMajorant] at hbound
  have hc : ENNReal.ofReal (2 * Real.pi) * volume (Icc (-2 : ℝ) 2) =
      ENNReal.ofReal (8 * Real.pi) := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hc, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbound
  convert hbound using 1
  congr 1
  ring

/-- The unit cutoff has a finite critical homogeneous seminorm. -/
theorem halfSobolevEnergy_unitCutoff_lt_top : halfSobolevEnergy unitCutoff < ∞ :=
  halfSobolevEnergy_unitCutoff_le.trans_lt ENNReal.ofReal_lt_top

/-- Equation (8), including the finiteness of the common seminorm. -/
theorem halfSobolevEnergy_cutoff_lt_top {R : ℝ} (hR : 0 < R) :
    halfSobolevEnergy (cutoff R) < ∞ := by
  rw [halfSobolevEnergy_cutoff hR]
  exact halfSobolevEnergy_unitCutoff_lt_top

end SineBetaTailTriviality
end
