module

public import SineBetaDLR.CircularJackVariance
public import SineBetaDLR.CircularJacksonKernel
public import SineBetaDLR.CircularVarianceInterface
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open AddCircle Filter Finset MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace SineBetaDLR

noncomputable section

def circularArcRepresentative (t : CircularAngle) : ℝ :=
  (AddCircle.equivIco (2 * Real.pi) 0 t : ℝ)

private theorem measurable_circularArcRepresentative : Measurable circularArcRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

private theorem circularArcRepresentative_mem (t : CircularAngle) :
    circularArcRepresentative t ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  simpa only [circularArcRepresentative, zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 t).property

private theorem coe_circularArcRepresentative (t : CircularAngle) :
    (circularArcRepresentative t : CircularAngle) = t :=
  AddCircle.coe_equivIco

private theorem circularArcRepresentative_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    circularArcRepresentative (t : CircularAngle) = t := by
  have ht' : t ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa only [zero_add] using ht
  unfold circularArcRepresentative
  rw [AddCircle.equivIco_coe_eq ht']

/-- The half-open arc `[0, ℓ)`, tested in its one-period representative. -/
def circularArcMark (ℓ : ℝ) (t : CircularAngle) : ℝ :=
  if circularArcRepresentative t < ℓ then 1 else 0

theorem measurable_circularArcMark (ℓ : ℝ) : Measurable (circularArcMark ℓ) :=
  Measurable.ite (measurableSet_lt measurable_circularArcRepresentative measurable_const)
    measurable_const measurable_const

theorem circularArcMark_nonneg (ℓ : ℝ) (t : CircularAngle) : 0 ≤ circularArcMark ℓ t := by
  unfold circularArcMark
  split_ifs <;> norm_num

theorem circularArcMark_le_one (ℓ : ℝ) (t : CircularAngle) : circularArcMark ℓ t ≤ 1 := by
  unfold circularArcMark
  split_ifs <;> norm_num

private theorem circularArcMark_zero (t : CircularAngle) : circularArcMark 0 t = 0 := by
  simp [circularArcMark, not_lt.mpr (circularArcRepresentative_mem t).1]

private theorem circularArcMark_coe {ℓ t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    circularArcMark ℓ (t : CircularAngle) = if t < ℓ then 1 else 0 := by
  rw [circularArcMark, circularArcRepresentative_coe ht]

private theorem circularArcRepresentative_sub (t : CircularAngle)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    circularArcRepresentative (t - (ℓ : CircularAngle)) =
      circularArcRepresentative t - ℓ + (2 * Real.pi) * circularArcMark ℓ t := by
  have ht := circularArcRepresentative_mem t
  by_cases h : circularArcRepresentative t < ℓ
  · have hrep : circularArcRepresentative t - ℓ + 2 * Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      rw [Set.mem_Ico] at ht ⊢
      exact ⟨by linarith [ht.1], by linarith⟩
    have hco : ((circularArcRepresentative t - ℓ + 2 * Real.pi : ℝ) : CircularAngle) =
        t - (ℓ : CircularAngle) := by
      rw [AddCircle.coe_add, AddCircle.coe_sub, coe_circularArcRepresentative, AddCircle.coe_period, add_zero]
    rw [← hco, circularArcRepresentative_coe hrep, circularArcMark, ite_eq_left h, mul_one]
  · have hrep : circularArcRepresentative t - ℓ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      rw [Set.mem_Ico] at ht ⊢
      exact ⟨by linarith, by linarith [ht.2]⟩
    have hco : ((circularArcRepresentative t - ℓ : ℝ) : CircularAngle) =
        t - (ℓ : CircularAngle) := by
      rw [AddCircle.coe_sub, coe_circularArcRepresentative]
    rw [← hco, circularArcRepresentative_coe hrep, circularArcMark, ite_eq_right h, mul_zero, add_zero]

private theorem circularArcMark_add (t : CircularAngle) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * Real.pi) :
    circularArcMark (a + b) t =
      circularArcMark a t + circularArcMark b (t - (a : CircularAngle)) := by
  have h₁ := circularArcRepresentative_sub t (add_nonneg ha hb) hab
  have h₂ := circularArcRepresentative_sub t ha (by linarith : a ≤ 2 * Real.pi)
  have h₃ := circularArcRepresentative_sub (t - (a : CircularAngle)) hb (by linarith : b ≤ 2 * Real.pi)
  rw [AddCircle.coe_add, ← sub_sub] at h₁
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  rw [mul_add]
  linear_combination -h₁ + h₂ + h₃

private theorem circularArcMark_shift_sub (t : CircularAngle) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) (hs : 0 ≤ s) (hsT : s ≤ 2 * Real.pi) :
    circularArcMark ℓ t - circularArcMark ℓ (t - (s : CircularAngle)) =
      circularArcMark s t - circularArcMark s (t - (ℓ : CircularAngle)) := by
  have h₁ := circularArcRepresentative_sub t hℓ hℓT
  have h₂ := circularArcRepresentative_sub (t - (s : CircularAngle)) hℓ hℓT
  have h₃ := circularArcRepresentative_sub t hs hsT
  have h₄ := circularArcRepresentative_sub (t - (ℓ : CircularAngle)) hs hsT
  rw [sub_right_comm t (s : CircularAngle) (ℓ : CircularAngle)] at h₂
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  rw [mul_sub, mul_sub]
  linear_combination -h₁ + h₂ + h₃ - h₄

private theorem circularArcMark_mul (t : CircularAngle) (q : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hq : (q : ℝ) * w ≤ 2 * Real.pi) :
    circularArcMark ((q : ℝ) * w) t =
      ∑ j ∈ Finset.range q, circularArcMark w (t - ((j : ℝ) * w : ℝ)) := by
  induction q with
  | zero => simp [circularArcMark_zero]
  | succ q ih =>
    have h' : (q : ℝ) * w ≤ 2 * Real.pi := by
      simp only [Nat.cast_succ, add_mul, one_mul] at hq
      linarith
    rw [Finset.sum_range_succ, ← ih h', Nat.cast_succ, add_mul, one_mul]
    exact circularArcMark_add t (by positivity) hw (by simpa only [Nat.cast_succ, add_mul, one_mul] using hq)

/-- The number of labelled entries in a half-open circular arc, as a real statistic. -/
def circularArcCount {N : ℕ} (ℓ : ℝ) (θ : Fin N → CircularAngle) : ℝ :=
  ∑ i, circularArcMark ℓ (θ i)

theorem measurable_circularArcCount {N : ℕ} (ℓ : ℝ) :
    Measurable (circularArcCount (N := N) ℓ) :=
  Finset.measurable_fun_sum _ (fun _ _ =>
    (measurable_circularArcMark ℓ).comp (measurable_pi_apply _))

private theorem circularArcCount_nonneg {N : ℕ} (ℓ : ℝ) (θ : Fin N → CircularAngle) :
    0 ≤ circularArcCount ℓ θ :=
  Finset.sum_nonneg (fun _ _ => circularArcMark_nonneg _ _)

private theorem circularArcCount_le {N : ℕ} (ℓ : ℝ) (θ : Fin N → CircularAngle) :
    circularArcCount ℓ θ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => circularArcMark_le_one _ _)
    _ = _ := by simp

private theorem circularArcCount_shift_sub {N : ℕ} (θ : Fin N → CircularAngle) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) (hs : 0 ≤ s) (hsT : s ≤ 2 * Real.pi) :
    circularArcCount ℓ θ - circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ) =
      circularArcCount s θ - circularArcCount s (rotateCircularAngles (-(ℓ : CircularAngle)) θ) := by
  unfold circularArcCount rotateCircularAngles
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by
    simpa only [neg_add_eq_sub] using circularArcMark_shift_sub (θ i) hℓ hℓT hs hsT)

private theorem circularArcCount_mul {N : ℕ} (θ : Fin N → CircularAngle) (q : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hq : (q : ℝ) * w ≤ 2 * Real.pi) :
    circularArcCount ((q : ℝ) * w) θ =
      ∑ j ∈ Finset.range q, circularArcCount w
        (rotateCircularAngles (-(↑((j : ℝ) * w) : CircularAngle)) θ) := by
  simp_rw [circularArcCount, circularArcMark_mul _ q hw hq, rotateCircularAngles, neg_add_eq_sub]
  rw [Finset.sum_comm]

private theorem integrable_circularArcCount_sq {N : ℕ} {β : ℝ} (hβ : 0 < β) (ℓ : ℝ) :
    Integrable (fun θ : Fin N → CircularAngle => (circularArcCount ℓ θ) ^ 2) (circularAngleLaw β N) := by
  let : IsProbabilityMeasure (circularAngleLaw β N) := circularAngleLaw_probability hβ N
  apply Integrable.of_bound ((measurable_circularArcCount (N := N) ℓ).pow_const 2).aestronglyMeasurable
    ((N : ℝ) ^ 2)
  exact Eventually.of_forall fun θ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (circularArcCount_nonneg _ _) (circularArcCount_le _ _) 2

private theorem continuous_rotateCircularAngles {N : ℕ} (a : CircularAngle) :
    Continuous (rotateCircularAngles (N := N) a) := by
  unfold rotateCircularAngles
  exact continuous_pi (fun i => (continuous_const : Continuous (fun _ : Fin N → CircularAngle => a)).add
    (continuous_apply i))

private theorem integral_circularArcCount_sq_rotate {N : ℕ} (β ℓ : ℝ) (a : CircularAngle) :
    (∫ θ, circularArcCount ℓ (rotateCircularAngles a θ) ^ 2 ∂circularAngleLaw β N) =
      ∫ θ, circularArcCount ℓ θ ^ 2 ∂circularAngleLaw β N := by
  rw [← integral_map (continuous_rotateCircularAngles a).measurable.aemeasurable
    ((measurable_circularArcCount ℓ).pow_const 2).aestronglyMeasurable,
    circularAngleLaw_rotation_invariant]

private theorem circularMode_zero {N : ℕ} (θ : Fin N → CircularAngle) :
    circularMode 0 θ = (N : ℂ) := by
  simp [circularMode]

private theorem integral_sq_dirichlet_statistic_le {β : ℝ} (hβ : 0 < β)
    {N M : ℕ} (hM : 0 < M) (hMN : 2 * M ≤ N) :
    (∫ θ : Fin N → CircularAngle, (∑ i, ‖circularDirichletSum M (θ i)‖ ^ 2) ^ 2
      ∂circularAngleLaw β N) ≤ (M : ℝ) ^ 2 * (N : ℝ) ^ 2 + 12 / β * (M : ℝ) ^ 4 := by
  let f (t : CircularAngle) : ℂ := ((‖circularDirichletSum M t‖ ^ 2 : ℝ) : ℂ)
  let a := fourierCoeff f
  let s := circularFrequencyBand M
  have hS (θ : Fin N → CircularAngle) :
      ((∑ i, ‖circularDirichletSum M (θ i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ s, a n * circularMode n θ := by
    have hcast : ((∑ i, ‖circularDirichletSum M (θ i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, f (θ i) := by
      simp only [f, Complex.ofReal_sum]
    rw [hcast]
    have hseries (t : CircularAngle) :
        f t = ∑ n ∈ s, a n * fourier n t := (circularDirichletSum_sq_bandlimited M).expansion t
    simp_rw [hseries]
    rw [sum_comm]
    exact sum_congr rfl (fun n _ => by simp [a, circularMode, Finset.mul_sum])
  have hReal (θ : Fin N → CircularAngle) :
      (∑ i, ‖circularDirichletSum M (θ i)‖ ^ 2) ^ 2 =
        ‖∑ n ∈ s, a n * circularMode n θ‖ ^ 2 := by
    rw [← hS, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hReal]
  rw [integral_sq_circularModes hβ]
  have hMo (n : ℤ) : ‖a n‖ ≤ (M : ℝ) := norm_fourierCoeff_circularDirichletSum_sq_le _ _
  have hCard : (s.card : ℝ) ≤ 3 * (M : ℝ) := by
    rw [show s.card = 2 * M + 1 from card_circularFrequencyBand M]
    exact_mod_cast (show 2 * M + 1 ≤ 3 * M by omega)
  have hTerm (k : ℤ) (hk : k ∈ s) :
      ‖a k‖ ^ 2 * (∫ θ, ‖circularMode k θ‖ ^ 2 ∂circularAngleLaw β N) ≤
        (if k = 0 then (M : ℝ) ^ 2 * (N : ℝ) ^ 2 else 0) + (M : ℝ) ^ 2 * (4 * M / β) := by
    have ha : ‖a k‖ ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMo k) 2
    by_cases hk₀ : k = 0
    · subst k
      have : IsProbabilityMeasure (circularAngleLaw β N) := circularAngleLaw_probability hβ N
      simp only [circularMode_zero, Complex.norm_natCast, integral_const, probReal_univ,
        one_smul, ite_true]
      calc
        _ ≤ (M : ℝ) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hkM : k.natAbs ≤ M := mem_circularFrequencyBand.mp hk
      have hkN : 2 * k.natAbs ≤ N := by omega
      have hkMoment := circularMode_secondMoment_le hβ k hk₀ hkN
      have hkBound : 4 * (k.natAbs : ℝ) / β ≤ 4 * (M : ℝ) / β := by gcongr
      simp only [ite_eq_right hk₀, zero_add]
      exact mul_le_mul ha (hkMoment.trans hkBound) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ k ∈ s, ((if k = 0 then (M : ℝ) ^ 2 * (N : ℝ) ^ 2 else 0) +
      (M : ℝ) ^ 2 * (4 * M / β)) := sum_le_sum hTerm
    _ = (M : ℝ) ^ 2 * (N : ℝ) ^ 2 + (s.card : ℝ) * ((M : ℝ) ^ 2 * (4 * M / β)) := by
      have hzero : (0 : ℤ) ∈ s := mem_circularFrequencyBand.mpr (by simp)
      simp [sum_add_distrib, hzero, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ 2 * (N : ℝ) ^ 2 + (3 * (M : ℝ)) * ((M : ℝ) ^ 2 * (4 * M / β)) :=
      by gcongr
    _ = _ := by ring

private theorem circularArcMark_le_dirichlet {M : ℕ} (hM : 0 < M) {ℓ : ℝ}
    (hℓ : ℓ ≤ (M : ℝ)⁻¹) (t : CircularAngle) :
    ((M : ℝ) / 2) ^ 2 * circularArcMark ℓ t ≤ ‖circularDirichletSum M t‖ ^ 2 := by
  by_cases hm : circularArcRepresentative t < ℓ
  · have ht : |circularArcRepresentative t| ≤ (M : ℝ)⁻¹ := by
      rw [abs_of_nonneg (circularArcRepresentative_mem t).1]
      exact hm.le.trans hℓ
    have he := half_mul_le_norm_circularDirichletSum hM ht
    rw [coe_circularArcRepresentative] at he
    rw [circularArcMark, ite_eq_left hm, mul_one]
    exact pow_le_pow_left₀ (by positivity) he 2
  · simp [circularArcMark, hm]

/-- The low-mode estimate controls the raw second moment on a microscopic arc. -/
theorem integral_sq_circularArcCount_short_le {β : ℝ} (hβ : 0 < β) {N M : ℕ}
    (hM : 0 < M) (hMN : 2 * M ≤ N) (hNM : N ≤ 8 * M) {ℓ : ℝ} (hℓ : ℓ ≤ (M : ℝ)⁻¹) :
    (∫ θ : Fin N → CircularAngle, circularArcCount ℓ θ ^ 2 ∂circularAngleLaw β N) ≤
      16 * (64 + 12 / β) := by
  let μ := circularAngleLaw β N
  let : IsProbabilityMeasure μ := circularAngleLaw_probability hβ N
  let G (θ : Fin N → CircularAngle) : ℝ := ∑ i, ‖circularDirichletSum M (θ i)‖ ^ 2
  have hG : Continuous G := continuous_finsetSum _ (fun i _ =>
    ((continuous_circularDirichletSum M).comp (continuous_apply i)).norm.pow 2)
  have hGI : Integrable (fun θ => (4 / (M : ℝ) ^ 2) ^ 2 * (G θ) ^ 2) μ :=
    ((hG.pow 2).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCount (θ : Fin N → CircularAngle) :
      circularArcCount ℓ θ ^ 2 ≤ (4 / (M : ℝ) ^ 2) ^ 2 * (G θ) ^ 2 := by
    have h := sum_le_sum (fun i (_ : i ∈ Finset.univ) => circularArcMark_le_dirichlet hM hℓ (θ i))
    rw [← mul_sum] at h
    have hc : circularArcCount ℓ θ ≤ (4 / (M : ℝ) ^ 2) * G θ := by
      change ((M : ℝ) / 2) ^ 2 * circularArcCount ℓ θ ≤ G θ at h
      rw [show ((M : ℝ) / 2) ^ 2 = (M : ℝ) ^ 2 / 4 by ring, mul_comm] at h
      apply (le_div_iff₀ (show 0 < (M : ℝ) ^ 2 / 4 by positivity)).mpr at h
      convert h using 1
      field_simp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (circularArcCount_nonneg _ _) hc 2
  calc
    _ ≤ ∫ θ, (4 / (M : ℝ) ^ 2) ^ 2 * (G θ) ^ 2 ∂μ :=
      integral_mono (integrable_circularArcCount_sq hβ _) hGI hCount
    _ ≤ (4 / (M : ℝ) ^ 2) ^ 2 * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2 + 12 / β * (M : ℝ) ^ 4) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_sq_dirichlet_statistic_le hβ hM hMN) (sq_nonneg _)
    _ = 16 * (((N : ℝ) / M) ^ 2 + 12 / β) := by
      field_simp
      ring
    _ ≤ _ := by
      have hN : (N : ℝ) ≤ 8 * (M : ℝ) := by exact_mod_cast hNM
      have h : (N : ℝ) / M ≤ 8 := (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr hN
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) / M) h 2
      nlinarith

private theorem integrate_rotated_statistic {N : ℕ} (β : ℝ) (a : CircularAngle)
    {f : (Fin N → CircularAngle) → ℝ} (hf : Measurable f) :
    (∫ θ, f (rotateCircularAngles a θ) ∂circularAngleLaw β N) =
      ∫ θ, f θ ∂circularAngleLaw β N := by
  rw [← integral_map (continuous_rotateCircularAngles a).measurable.aemeasurable
    hf.aestronglyMeasurable, circularAngleLaw_rotation_invariant]

private theorem integrable_circularArcCount_sq_rotate {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (ℓ : ℝ) (a : CircularAngle) :
    Integrable (fun θ : Fin N → CircularAngle => circularArcCount ℓ (rotateCircularAngles a θ) ^ 2)
      (circularAngleLaw β N) := by
  have hp : MeasurePreserving (rotateCircularAngles (N := N) a) (circularAngleLaw β N)
      (circularAngleLaw β N) :=
    ⟨(continuous_rotateCircularAngles a).measurable, circularAngleLaw_rotation_invariant β N a⟩
  have hi := integrable_circularArcCount_sq (N := N) hβ ℓ
  exact (hp.integrable_comp hi.aestronglyMeasurable).mpr hi

private theorem integral_sq_circularArcCount_le {β : ℝ} (hβ : 0 < β) {N M : ℕ}
    (hM : 0 < M) (hMN : 2 * M ≤ N) (hNM : N ≤ 8 * M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    (∫ θ : Fin N → CircularAngle, circularArcCount ℓ θ ^ 2 ∂circularAngleLaw β N) ≤
      (1 + (M : ℝ) * ℓ) ^ 2 * (16 * (64 + 12 / β)) := by
  let q := ⌊(M : ℝ) * ℓ⌋₊ + 1
  have hq : 0 < (q : ℝ) := by positivity
  have hqUpper : (q : ℝ) ≤ 1 + (M : ℝ) * ℓ := by
    have h := Nat.floor_le (show 0 ≤ (M : ℝ) * ℓ by positivity)
    change (↑(⌊(M : ℝ) * ℓ⌋₊ + 1) : ℝ) ≤ _
    push_cast
    linarith
  let w := ℓ / (q : ℝ)
  have hw : 0 ≤ w := div_nonneg hℓ hq.le
  have hwShort : w ≤ (M : ℝ)⁻¹ := by
    change ℓ / (q : ℝ) ≤ (M : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ hq (Nat.cast_pos.mpr hM), one_mul, mul_comm]
    exact (by simpa only [q, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((M : ℝ) * ℓ)).le)
  have hqw : (q : ℝ) * w = ℓ := by dsimp only [w]; field_simp
  let C (j : ℕ) (θ : Fin N → CircularAngle) := circularArcCount w
    (rotateCircularAngles (-(↑((j : ℝ) * w) : CircularAngle)) θ)
  have hf (j : ℕ) : Integrable (fun θ => (C j θ) ^ 2) (circularAngleLaw β N) :=
    integrable_circularArcCount_sq_rotate hβ _ _
  have hPack (θ : Fin N → CircularAngle) :
      circularArcCount ℓ θ ^ 2 ≤ (q : ℝ) * ∑ j ∈ Finset.range q, (C j θ) ^ 2 := by
    have he := circularArcCount_mul θ q hw (hqw ▸ hℓT)
    rw [hqw] at he
    rw [he]
    simpa only [Finset.card_range, C] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := fun j => C j θ))
  have hSmall (j : ℕ) :
      (∫ θ, (C j θ) ^ 2 ∂circularAngleLaw β N) ≤ 16 * (64 + 12 / β) := by
    rw [show (∫ θ, (C j θ) ^ 2 ∂circularAngleLaw β N) =
        ∫ θ, circularArcCount w θ ^ 2 ∂circularAngleLaw β N from
      integral_circularArcCount_sq_rotate β w _]
    exact integral_sq_circularArcCount_short_le hβ hM hMN hNM hwShort
  calc
    _ ≤ ∫ θ, (q : ℝ) * ∑ j ∈ Finset.range q, (C j θ) ^ 2 ∂circularAngleLaw β N :=
      integral_mono (integrable_circularArcCount_sq hβ _)
        ((integrable_finsetSum _ (fun j _ => hf j)).const_mul _) hPack
    _ = (q : ℝ) * ∑ j ∈ Finset.range q, ∫ θ, (C j θ) ^ 2 ∂circularAngleLaw β N := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hf j)]
    _ ≤ (q : ℝ) * ∑ _j ∈ Finset.range q, (16 * (64 + 12 / β) : ℝ) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hSmall j)) hq.le
    _ = (q : ℝ) ^ 2 * (16 * (64 + 12 / β)) := by simp [nsmul_eq_mul, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hqUpper 2) (by positivity)

private theorem circularArcCount_sub_shift_integrable {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (ℓ : ℝ) (s : ℝ) :
    Integrable (fun θ : Fin N → CircularAngle =>
      (circularArcCount ℓ θ - circularArcCount ℓ
        (rotateCircularAngles (-(s : CircularAngle)) θ)) ^ 2) (circularAngleLaw β N) := by
  let : IsProbabilityMeasure (circularAngleLaw β N) := circularAngleLaw_probability hβ N
  have hMeasure := (measurable_circularArcCount (N := N) ℓ).sub
    ((measurable_circularArcCount ℓ).comp (continuous_rotateCircularAngles (-(s : CircularAngle))).measurable)
  apply Integrable.of_bound (hMeasure.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
  exact Eventually.of_forall fun θ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), abs_le]
    dsimp only [Pi.sub_apply, Function.comp_apply]
    constructor <;> linarith [circularArcCount_nonneg ℓ θ, circularArcCount_le ℓ θ,
      circularArcCount_nonneg ℓ (rotateCircularAngles (-(s : CircularAngle)) θ),
      circularArcCount_le ℓ (rotateCircularAngles (-(s : CircularAngle)) θ)]

private theorem integral_sq_circularArcCount_sub_shift_nonneg {β : ℝ} (hβ : 0 < β)
    {N M : ℕ} (hM : 0 < M) (hMN : 2 * M ≤ N) (hNM : N ≤ 8 * M) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) (hs : 0 ≤ s) (hsT : s ≤ 2 * Real.pi) :
    (∫ θ : Fin N → CircularAngle,
      (circularArcCount ℓ θ - circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ)) ^ 2
      ∂circularAngleLaw β N) ≤ 2 * ((1 + (M : ℝ) * s) ^ 2 * (16 * (64 + 12 / β))) := by
  simp_rw [fun θ : Fin N → CircularAngle => circularArcCount_shift_sub θ hℓ hℓT hs hsT]
  have hFirst := integrable_circularArcCount_sq (N := N) hβ s
  have hSecond := integrable_circularArcCount_sq_rotate (N := N) hβ s (-(ℓ : CircularAngle))
  have hBound := integral_sq_circularArcCount_le hβ hM hMN hNM hs hsT
  calc
    _ ≤ ∫ θ, circularArcCount s θ ^ 2 +
        (circularArcCount s (rotateCircularAngles (-(ℓ : CircularAngle)) θ)) ^ 2
        ∂circularAngleLaw β N := by
      apply integral_mono (circularArcCount_sub_shift_integrable hβ _ _) (hFirst.add hSecond)
      intro θ
      dsimp only [Pi.add_apply]
      nlinarith only [mul_nonneg (circularArcCount_nonneg s θ)
        (circularArcCount_nonneg s (rotateCircularAngles (-(ℓ : CircularAngle)) θ))]
    _ = 2 * ∫ θ, circularArcCount s θ ^ 2 ∂circularAngleLaw β N := by
      rw [integral_add hFirst hSecond, integral_circularArcCount_sq_rotate]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by norm_num)

/-- Translation of an arc only changes two endpoint arcs. This bound includes
both signs of a shift in the centered fundamental interval. -/
theorem integral_sq_circularArcCount_sub_shift_le {β : ℝ} (hβ : 0 < β)
    {N M : ℕ} (hM : 0 < M) (hMN : 2 * M ≤ N) (hNM : N ≤ 8 * M) {ℓ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) (hs : |s| ≤ Real.pi) :
    (∫ θ : Fin N → CircularAngle,
      (circularArcCount ℓ θ - circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ)) ^ 2
      ∂circularAngleLaw β N) ≤ 2 * ((1 + (M : ℝ) * |s|) ^ 2 * (16 * (64 + 12 / β))) := by
  by_cases hpos : 0 ≤ s
  · rw [abs_of_nonneg hpos] at hs ⊢
    exact integral_sq_circularArcCount_sub_shift_nonneg hβ hM hMN hNM hℓ hℓT hpos
      (hs.trans (by linarith [Real.pi_pos]))
  · have hneg : s < 0 := lt_of_not_ge hpos
    rw [abs_of_neg hneg] at hs ⊢
    let f (θ : Fin N → CircularAngle) :=
      (circularArcCount ℓ θ - circularArcCount ℓ
        (rotateCircularAngles (-(s : CircularAngle)) θ)) ^ 2
    have hF : Measurable f := ((measurable_circularArcCount ℓ).sub
      ((measurable_circularArcCount ℓ).comp
        (continuous_rotateCircularAngles (-(s : CircularAngle))).measurable)).pow_const 2
    change (∫ θ, f θ ∂circularAngleLaw β N) ≤ _
    rw [← integrate_rotated_statistic β (s : CircularAngle) hF]
    have hEq (θ : Fin N → CircularAngle) :
        f (rotateCircularAngles (s : CircularAngle) θ) =
          (circularArcCount ℓ θ - circularArcCount ℓ
            (rotateCircularAngles (-((-s : ℝ) : CircularAngle)) θ)) ^ 2 := by
      have hRot : rotateCircularAngles (-(s : CircularAngle))
          (rotateCircularAngles (s : CircularAngle) θ) = θ := by
        funext i
        simp [rotateCircularAngles]
      dsimp only [f]
      rw [hRot, AddCircle.coe_neg, neg_neg]
      ring
    simp_rw [hEq]
    exact integral_sq_circularArcCount_sub_shift_nonneg hβ hM hMN hNM hℓ hℓT
      (neg_nonneg.mpr hneg.le) (hs.trans (by linarith [Real.pi_pos]))

private theorem fourierCoeff_circularArcMark_eq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi)
    (m : ℤ) :
    fourierCoeff (fun t : CircularAngle => (circularArcMark ℓ t : ℂ)) m =
      (2 * Real.pi)⁻¹ • ∫ t in 0..ℓ, fourier (-m) (t : CircularAngle) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, one_div, zero_add]
  congr 1
  have hEq : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc 0 (2 * Real.pi) →
      fourier (-m) (x : CircularAngle) • (circularArcMark ℓ (x : CircularAngle) : ℂ) =
        (Ioc 0 ℓ).indicator (fun x : ℝ => fourier (-m) (x : CircularAngle)) x := by
    filter_upwards [(volume : Measure ℝ).ae_ne ℓ, (volume : Measure ℝ).ae_ne (2 * Real.pi)]
      with x hxℓ hxT hx
    rw [uIoc_of_le Real.two_pi_pos.le, Set.mem_Ioc] at hx
    have hRep : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hx.1.le, lt_of_le_of_ne hx.2 hxT⟩
    rw [circularArcMark_coe hRep]
    by_cases h : x < ℓ
    · simp [h, Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) ℓ from ⟨hx.1, h.le⟩), smul_eq_mul]
    · have hnot : x ∉ Ioc (0 : ℝ) ℓ := fun hw => h (lt_of_le_of_ne hw.2 hxℓ)
      simp [h, Set.indicator_of_notMem hnot]
  rw [intervalIntegral.integral_congr_ae hEq,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hℓT), ← intervalIntegral.integral_of_le hℓ]

private theorem fourierCoeff_circularArcMark_zero {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    fourierCoeff (fun t : CircularAngle => (circularArcMark ℓ t : ℂ)) 0 =
      ((ℓ / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [fourierCoeff_circularArcMark_eq hℓ hℓT]
  simp only [neg_zero, fourier_zero, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [Complex.real_smul, mul_one, div_eq_mul_inv, mul_comm]

private theorem norm_fourierCoeff_circularArcMark_le_length {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) (m : ℤ) :
    ‖fourierCoeff (fun t : CircularAngle => (circularArcMark ℓ t : ℂ)) m‖ ≤ ℓ / (2 * Real.pi) := by
  rw [fourierCoeff_circularArcMark_eq hℓ hℓT, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t in 0..ℓ, ‖fourier (-m) (t : CircularAngle)‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hℓ) (by positivity)
    _ = _ := by
      have hn (t : ℝ) : ‖fourier (-m) (t : CircularAngle)‖ = 1 := Circle.norm_coe _
      simp_rw [hn, intervalIntegral.integral_const, sub_zero]
      ring

private theorem norm_fourierCoeff_circularArcMark_le_frequency {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) {m : ℤ} (hm : m ≠ 0) :
    ‖fourierCoeff (fun t : CircularAngle => (circularArcMark ℓ t : ℂ)) m‖ ≤
      (m.natAbs : ℝ)⁻¹ := by
  let T : ℝ := 2 * Real.pi
  let z : ℂ := (T : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
  have hInt : IntervalIntegrable (fun t : ℝ => fourier (-m) (t : CircularAngle)) volume 0 ℓ :=
    ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
  have hE : (∫ t in 0..ℓ, fourier (-m) (t : CircularAngle)) =
      z * (fourier (-m) (ℓ : CircularAngle) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => has_antideriv_at_fourier_neg circularAnglePeriodPositive hm x) hInt]
    simp only [z, T, AddCircle.coe_zero, fourier_eval_zero, mul_sub, mul_one]
  have hM : 0 < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hAbs : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hz : ‖z‖ = (m.natAbs : ℝ)⁻¹ := by
    unfold z T
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      Complex.norm_intCast, hAbs, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
    field_simp
  have hB : ‖fourier (-m) (ℓ : CircularAngle) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by
      rw [show ‖fourier (-m) (ℓ : CircularAngle)‖ = 1 from Circle.norm_coe _, norm_one]
      norm_num)
  rw [fourierCoeff_circularArcMark_eq hℓ hℓT, hE, norm_smul, norm_mul,
    Real.norm_of_nonneg (by positivity), hz]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((m.natAbs : ℝ)⁻¹ * 2) := by gcongr
    _ = (2 * (2 * Real.pi)⁻¹) * (m.natAbs : ℝ)⁻¹ := by ring
    _ ≤ _ := by
      have h : 2 * (2 * Real.pi)⁻¹ ≤ (1 : ℝ) := by
        rw [← div_eq_mul_inv, div_le_one Real.two_pi_pos]
        linarith [Real.two_le_pi]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hM.le)

private theorem frequency_min_weight_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    t * min x t⁻¹ ^ 2 ≤ 2 * (x / (1 + t * x)) := by
  by_cases h : x ≤ t⁻¹
  · rw [min_eq_left h]
    have htx : t * x ≤ 1 := by
      rw [← one_div] at h
      exact (le_div_iff₀ ht).mp h |> fun h => by simpa only [mul_comm] using h
    have hdx : (t * x) * (1 + t * x) ≤ 2 :=
      (mul_le_mul htx (show 1 + t * x ≤ 2 by linarith) (by positivity) zero_le_one).trans_eq (by ring)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = ((t * x) * (1 + t * x)) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdx hx
  · have h' := le_of_not_ge h
    rw [min_eq_right h']
    have htx : 1 ≤ t * x := by
      rw [← one_div, div_le_iff₀ ht, mul_comm] at h'
      exact h'
    rw [show t * t⁻¹ ^ 2 = t⁻¹ by field_simp, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    rw [show t⁻¹ * (1 + t * x) = t⁻¹ + x by field_simp]
    linarith

private theorem sum_weighted_inv_le_log (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ Finset.range d, x / (1 + ((j : ℝ) + 1) * x)) ≤ Real.log (1 + (d : ℝ) * x) := by
  let b (j : ℕ) := Real.log (1 + (j : ℝ) * x)
  have hTerm (j : ℕ) : x / (1 + ((j : ℝ) + 1) * x) ≤ b (j + 1) - b j := by
    let A := 1 + (j : ℝ) * x
    let B := 1 + ((j : ℝ) + 1) * x
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hA hB)
    rw [Real.log_div hA.ne' hB.ne'] at h
    have ha : A / B - 1 = -(x / B) := by dsimp [A, B]; field_simp; ring
    rw [ha] at h
    dsimp only [b]
    push_cast
    simpa only [neg_neg, neg_sub, A, B] using neg_le_neg h
  calc
    _ ≤ ∑ j ∈ Finset.range d, (b (j + 1) - b j) := sum_le_sum (fun j _ => hTerm j)
    _ = _ := by simpa [b] using Finset.sum_range_sub b d

private theorem measurable_shifted_circularArcCount {N : ℕ} (ℓ : ℝ) :
    Measurable (fun p : (Fin N → CircularAngle) × ℝ =>
      circularArcCount ℓ (rotateCircularAngles (-(p.2 : CircularAngle)) p.1)) := by
  apply (measurable_circularArcCount ℓ).comp
  apply measurable_pi_iff.mpr
  intro i
  exact ((AddCircle.measurable_mk' : Measurable (fun s : ℝ => (s : CircularAngle))).comp
    measurable_snd).neg.add ((measurable_pi_apply i).comp measurable_fst)

private theorem abs_circularArcCount_sub_le {N : ℕ} (ℓ : ℝ)
    (θ ψ : Fin N → CircularAngle) :
    |circularArcCount ℓ θ - circularArcCount ℓ ψ| ≤ (N : ℝ) := by
  rw [abs_le]
  constructor <;> linarith [circularArcCount_nonneg ℓ θ, circularArcCount_nonneg ℓ ψ,
    circularArcCount_le ℓ θ, circularArcCount_le ℓ ψ]

private def smoothedCircularArcCount {N : ℕ} (M : ℕ) (ℓ : ℝ) (θ : Fin N → CircularAngle) : ℝ :=
  ∫ s, circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ) ∂circularJacksonLaw M

private theorem measurable_smoothedCircularArcCount {N : ℕ} {M : ℕ} (hM : 0 < M) (ℓ : ℝ) :
    Measurable (smoothedCircularArcCount (N := N) M ℓ) := by
  let : IsProbabilityMeasure (circularJacksonLaw M) := circularJacksonLaw_probability hM
  exact (measurable_shifted_circularArcCount ℓ).stronglyMeasurable.integral_prod_right'.measurable

private theorem smoothedCircularArcCount_nonneg {N M : ℕ} (ℓ : ℝ) (θ : Fin N → CircularAngle) :
    0 ≤ smoothedCircularArcCount M ℓ θ :=
  integral_nonneg (fun _ => circularArcCount_nonneg _ _)

private theorem smoothedCircularArcCount_le {N M : ℕ} (hM : 0 < M)
    (ℓ : ℝ) (θ : Fin N → CircularAngle) :
    smoothedCircularArcCount M ℓ θ ≤ (N : ℝ) := by
  let : IsProbabilityMeasure (circularJacksonLaw M) := circularJacksonLaw_probability hM
  have hM' : Measurable (fun s : ℝ => circularArcCount ℓ
      (rotateCircularAngles (-(s : CircularAngle)) θ)) :=
    (measurable_circularArcCount (N := N) ℓ).comp
      (measurable_pi_iff.mpr fun i => (AddCircle.measurable_mk' :
        Measurable (fun s : ℝ => (s : CircularAngle))).neg.add_const (θ i))
  have hI := Integrable.of_bound (μ := circularJacksonLaw M) hM'.aestronglyMeasurable (N : ℝ)
    (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (circularArcCount_nonneg _ _)]; exact circularArcCount_le _ _)
  have h := integral_mono hI (integrable_const (N : ℝ))
    (fun s => circularArcCount_le ℓ (rotateCircularAngles (-(s : CircularAngle)) θ))
  simpa only [smoothedCircularArcCount, integral_const, probReal_univ, one_smul] using h

private theorem integral_sq_circularArcCount_sub_smoothed_le {β : ℝ} (hβ : 0 < β)
    {N M : ℕ} (hM : 0 < M) (hMN : 2 * M ≤ N) (hNM : N ≤ 8 * M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    (∫ θ : Fin N → CircularAngle, (circularArcCount ℓ θ - smoothedCircularArcCount M ℓ θ) ^ 2
      ∂circularAngleLaw β N) ≤ (4 * (16 * (64 + 12 / β))) * (1 + 32 * (1 + Real.pi ^ 4)) := by
  let μ := circularAngleLaw β N
  let ν := circularJacksonLaw M
  let : IsProbabilityMeasure μ := circularAngleLaw_probability hβ N
  let : IsProbabilityMeasure ν := circularJacksonLaw_probability hM
  let C : ℝ := 16 * (64 + 12 / β)
  have hC : 0 ≤ C := by positivity
  let D (θ : Fin N → CircularAngle) (s : ℝ) :=
    circularArcCount ℓ θ - circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ)
  have hD : Measurable (Function.uncurry D) :=
    ((measurable_circularArcCount ℓ).comp measurable_fst).sub (measurable_shifted_circularArcCount ℓ)
  have hDB (θ : Fin N → CircularAngle) (s : ℝ) : |D θ s| ≤ (N : ℝ) :=
    abs_circularArcCount_sub_le ℓ _ _
  have hDD : Integrable (fun p : (Fin N → CircularAngle) × ℝ => D p.1 p.2 ^ 2) (μ.prod ν) := by
    apply Integrable.of_bound (hD.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
    exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
      change |D p.1 p.2| ≤ (N : ℝ)
      exact hDB p.1 p.2
  have hJ (θ : Fin N → CircularAngle) :
      (circularArcCount ℓ θ - smoothedCircularArcCount M ℓ θ) ^ 2 ≤ ∫ s, D θ s ^ 2 ∂ν := by
    have hDθ : Measurable (D θ) := hD.of_uncurry_left (f := D) (x := θ)
    have hDθI : Integrable (D θ) ν :=
      Integrable.of_bound hDθ.aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hDB θ s)
    have hDθ₂ : Integrable (fun s => D θ s ^ 2) ν := by
      apply Integrable.of_bound (hDθ.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
      exact Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))] using hDB θ s)
    have hInt : Integrable (fun s : ℝ => circularArcCount ℓ
        (rotateCircularAngles (-(s : CircularAngle)) θ)) ν := by
      have hM' := (measurable_shifted_circularArcCount ℓ).comp
        (measurable_const.prodMk measurable_id : Measurable fun s : ℝ => (θ, s))
      apply Integrable.of_bound hM'.aestronglyMeasurable (N : ℝ)
      exact Eventually.of_forall fun s => by
        change ‖circularArcCount ℓ (rotateCircularAngles (-(s : CircularAngle)) θ)‖ ≤ (N : ℝ)
        rw [Real.norm_of_nonneg (circularArcCount_nonneg _ _)]
        exact circularArcCount_le _ _
    have hS : ∫ s, D θ s ∂ν = circularArcCount ℓ θ - smoothedCircularArcCount M ℓ θ := by
      unfold D smoothedCircularArcCount
      rw [integral_sub (integrable_const _) hInt, integral_const, probReal_univ, one_smul]
    have hConv : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) :=
      (Even.strictConvexOn_pow (show Even 2 by decide) (by decide)).convexOn
    have hJensen := hConv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall (fun _ => Set.mem_univ _)) hDθI hDθ₂
    simpa only [Function.comp_def, hS] using hJensen
  have hDiff : Integrable (fun θ : Fin N → CircularAngle =>
      (circularArcCount ℓ θ - smoothedCircularArcCount M ℓ θ) ^ 2) μ := by
    apply Integrable.of_bound (((measurable_circularArcCount ℓ).sub
      (measurable_smoothedCircularArcCount hM ℓ)).pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), abs_le]
      dsimp only [Pi.sub_apply]
      constructor <;> linarith [circularArcCount_nonneg ℓ θ, circularArcCount_le ℓ θ,
        smoothedCircularArcCount_nonneg (M := M) ℓ θ, smoothedCircularArcCount_le hM ℓ θ]
  have hν₂ : Integrable (fun s : ℝ => s ^ 2) ν := by
    apply Integrable.of_bound ((continuous_id.pow _).aestronglyMeasurable) (Real.pi ^ 2)
    filter_upwards [ae_circularJacksonLaw_mem M] with s hs
    change ‖s ^ 2‖ ≤ Real.pi ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg Real.pi_pos.le, abs_le]; exact hs)
  calc
    _ ≤ ∫ θ, (∫ s, D θ s ^ 2 ∂ν) ∂μ := integral_mono hDiff hDD.integral_prod_left hJ
    _ = ∫ s, (∫ θ, D θ s ^ 2 ∂μ) ∂ν := integral_integral_swap hDD
    _ ≤ ∫ s : ℝ, 4 * C * (1 + (M : ℝ) ^ 2 * s ^ 2) ∂ν := by
      apply integral_mono_ae hDD.integral_prod_right
        (((integrable_const (1 : ℝ)).add (hν₂.const_mul ((M : ℝ) ^ 2))).const_mul (4 * C))
      filter_upwards [ae_circularJacksonLaw_mem M] with s hs
      have hs' : |s| ≤ Real.pi := abs_le.mpr hs
      have h := integral_sq_circularArcCount_sub_shift_le hβ hM hMN hNM hℓ hℓT hs'
      change (∫ θ, D θ s ^ 2 ∂μ) ≤ _ at h
      refine h.trans ?_
      have hB : (1 + (M : ℝ) * |s|) ^ 2 ≤ 2 * (1 + (M : ℝ) ^ 2 * s ^ 2) := by
        simpa only [one_pow, mul_pow, sq_abs] using
          (add_sq_le (a := (1 : ℝ)) (b := (M : ℝ) * |s|))
      calc
        _ = 2 * C * (1 + (M : ℝ) * |s|) ^ 2 := by dsimp only [C]; ring
        _ ≤ 2 * C * (2 * (1 + (M : ℝ) ^ 2 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ = _ := by dsimp only [Pi.add_apply]; ring
    _ = 4 * C * (1 + (M : ℝ) ^ 2 * ∫ s : ℝ, s ^ 2 ∂ν) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hν₂.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ _ := by
      have h := integral_sq_circularJacksonLaw_le hM
      have hM₂ : (M : ℝ) ^ 2 * (32 * (1 + Real.pi ^ 4) / (M : ℝ) ^ 2) =
          32 * (1 + Real.pi ^ 4) := by field_simp
      rw [← hM₂]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) 1) (by positivity)

private theorem fourier_sub_angle (m : ℤ) (t s : CircularAngle) :
    fourier m (t - s) = fourier m t * fourier (-m) s := by
  rw [sub_eq_add_neg]
  simp only [fourier_apply, zsmul_add, zsmul_neg, neg_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

private def smoothedArcFourierCoeff (M : ℕ) (ℓ : ℝ) (m : ℤ) : ℂ :=
  fourierCoeff (fun s => (circularJacksonKernel M s : ℂ)) m *
    fourierCoeff (fun s => (circularArcMark ℓ s : ℂ)) m

private theorem integrable_circularArcMark_complex_comp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → CircularAngle} (hf : Measurable f) (ℓ : ℝ) :
    Integrable (fun x => (circularArcMark ℓ (f x) : ℂ)) μ := by
  have hM : Measurable (fun x => (circularArcMark ℓ (f x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_circularArcMark ℓ).comp hf)
  apply Integrable.of_bound hM.aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (circularArcMark_nonneg _ _)]
    exact circularArcMark_le_one _ _

private theorem integral_circularArcMark_shift_eq_fourier (M : ℕ) (ℓ : ℝ) (t : CircularAngle) :
    (∫ s, (circularArcMark ℓ (t - (s : CircularAngle)) : ℂ) ∂circularJacksonLaw M) =
      ∑ m ∈ circularFrequencyBand (2 * M), smoothedArcFourierCoeff M ℓ m * fourier m t := by
  let f (s : CircularAngle) : ℂ := (circularArcMark ℓ s : ℂ)
  let k (s : CircularAngle) : ℂ := (circularJacksonKernel M s : ℂ)
  let G (s : CircularAngle) : ℂ := k s * f (t - s)
  let H := (AddCircle.haarAddCircle : Measure CircularAngle)
  have hG : Measurable G :=
    (Complex.continuous_ofReal.comp (continuous_circularJacksonKernel M)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_circularArcMark ℓ).comp (measurable_const.sub measurable_id)))
  have hF : Integrable f H := integrable_circularArcMark_complex_comp measurable_id ℓ
  have hS : MeasurePreserving (fun s : CircularAngle => t - s) H H :=
    H.measurePreserving_sub_left t
  change (∫ s, f (t - (s : CircularAngle)) ∂circularJacksonLaw M) = _
  rw [integral_circularJacksonLaw_comp_coe M (fun s : CircularAngle => f (t - s)),
    circularAngleHaar_eq_haarAddCircle]
  simp only [Complex.real_smul]
  change (∫ s, G s ∂H) = _
  have hR : (∫ s, G s ∂H) = ∫ s, k (t - s) * f s ∂H := by
    have h : (fun s : CircularAngle => k (t - s) * f s) = G ∘ fun s => t - s := by
      funext s
      exact congrArg (fun z : CircularAngle => k (t - s) * f z) (sub_sub_cancel t s).symm
    rw [h]
    exact (hS.integral_comp ((MeasurableEquiv.subLeft t).measurableEmbedding) G).symm
  rw [hR]
  let c := fourierCoeff k
  let E (m : ℤ) (s : CircularAngle) := c m * fourier m t * (fourier (-m) s * f s)
  have hSeries (s : CircularAngle) :
      k (t - s) * f s = ∑ m ∈ circularFrequencyBand (2 * M), E m s := by
    have hs : k (t - s) =
        ∑ m ∈ circularFrequencyBand (2 * M), c m * fourier m (t - s) :=
      (circularJacksonKernel_bandlimited M).expansion (t - s)
    rw [hs, sum_mul]
    apply sum_congr rfl
    intro m _
    rw [fourier_sub_angle]
    dsimp only [E]
    ring
  simp_rw [hSeries]
  have hInt (m : ℤ) : Integrable (E m) H := by
    apply Integrable.const_mul _ (c m * fourier m t)
    simpa only [smul_eq_mul] using hF.fourier_smul (-m)
  rw [integral_finsetSum _ (fun m _ => hInt m)]
  apply sum_congr rfl
  intro m _
  unfold E
  rw [integral_const_mul]
  change (c m * fourier m t) * fourierCoeff f m = _
  unfold smoothedArcFourierCoeff
  change (c m * fourier m t) * fourierCoeff f m = (c m * fourierCoeff f m) * fourier m t
  ring

private theorem smoothedCircularArcCount_fourier {N M : ℕ} (hM : 0 < M) (ℓ : ℝ)
    (θ : Fin N → CircularAngle) :
    (smoothedCircularArcCount M ℓ θ : ℂ) =
      ∑ m ∈ circularFrequencyBand (2 * M), smoothedArcFourierCoeff M ℓ m * circularMode m θ := by
  let ν := circularJacksonLaw M
  let : IsProbabilityMeasure ν := circularJacksonLaw_probability hM
  unfold smoothedCircularArcCount
  rw [← integral_complex_ofReal]
  simp only [circularArcCount, rotateCircularAngles, neg_add_eq_sub, Complex.ofReal_sum]
  have h (i : Fin N) : Integrable
      (fun s : ℝ => (circularArcMark ℓ (θ i - (s : CircularAngle)) : ℂ)) ν :=
    integrable_circularArcMark_complex_comp (measurable_const.sub AddCircle.measurable_mk') ℓ
  rw [integral_finsetSum _ (fun i _ => h i)]
  change (∑ i : Fin N, ∫ s : ℝ, (circularArcMark ℓ (θ i - (s : CircularAngle)) : ℂ)
    ∂circularJacksonLaw M) = _
  simp_rw [integral_circularArcMark_shift_eq_fourier]
  rw [sum_comm]
  exact sum_congr rfl (fun m _ => (mul_sum _ _ _).symm)

private theorem smoothedArcFourierCoeff_zero {M : ℕ} (hM : 0 < M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    smoothedArcFourierCoeff M ℓ 0 = ((ℓ / (2 * Real.pi) : ℝ) : ℂ) := by
  unfold smoothedArcFourierCoeff
  rw [fourierCoeff_circularArcMark_zero hℓ hℓT]
  have hK : fourierCoeff (fun s => (circularJacksonKernel M s : ℂ)) 0 = 1 := by
    rw [fourierCoeff, ← circularAngleHaar_eq_haarAddCircle]
    simp only [neg_zero, fourier_zero, one_smul, integral_complex_ofReal,
      integral_circularJacksonKernel hM, Complex.ofReal_one]
  rw [hK, one_mul]

private theorem norm_smoothedArcFourierCoeff_le {M : ℕ} (hM : 0 < M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) {m : ℤ} (hm : m ≠ 0) :
    ‖smoothedArcFourierCoeff M ℓ m‖ ≤ min (ℓ / (2 * Real.pi)) (m.natAbs : ℝ)⁻¹ := by
  rw [smoothedArcFourierCoeff, norm_mul]
  calc
    _ ≤ 1 * ‖fourierCoeff (fun s => (circularArcMark ℓ s : ℂ)) m‖ :=
      mul_le_mul_of_nonneg_right (norm_fourierCoeff_circularJacksonKernel_le hM m) (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact le_min (norm_fourierCoeff_circularArcMark_le_length hℓ hℓT m)
        (norm_fourierCoeff_circularArcMark_le_frequency hℓ hℓT hm)

private theorem sum_natAbs_frequencyBand_erase_le (d : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    (∑ m ∈ (circularFrequencyBand d).erase 0, g m.natAbs) ≤
      2 * ∑ j ∈ Finset.range d, g (j + 1) := by
  let s := (circularFrequencyBand d).erase 0
  let t := Finset.Icc 1 d
  have hMap (m : ℤ) (hm : m ∈ s) : m.natAbs ∈ t := by
    obtain ⟨hm₀, hmD⟩ := Finset.mem_erase.mp hm
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm₀, mem_circularFrequencyBand.mp hmD⟩
  change (∑ m ∈ s, g m.natAbs) ≤ _
  rw [← sum_fiberwise_of_maps_to hMap (fun m => g m.natAbs)]
  have hTerm (j : ℕ) (_ : j ∈ t) : (∑ m ∈ s with m.natAbs = j, g m.natAbs) ≤ 2 * g j := by
    let u := s.filter (fun m => m.natAbs = j)
    have hSub : u ⊆ {(j : ℤ), -(j : ℤ)} := by
      intro m hm
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        Int.natAbs_eq_iff.mp (Finset.mem_filter.mp hm).2
    have hCard : u.card ≤ 2 := (Finset.card_le_card hSub).trans
      (Finset.card_pair_eq_one_or_two.elim (fun h => h ▸ by decide) (fun h => h.le))
    calc
      _ = ∑ _m ∈ u, g j := Finset.sum_congr rfl (fun m hm => by
        rw [(Finset.mem_filter.mp hm).2])
      _ = (u.card : ℝ) * g j := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (hg j)
  calc
    _ ≤ ∑ j ∈ t, 2 * g j := Finset.sum_le_sum hTerm
    _ = 2 * ∑ j ∈ Finset.range d, g (j + 1) := by
      rw [← mul_sum]
      congr 1
      unfold t
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 d (c := 1),
        zero_add, Finset.Ico_add_one_right_eq_Icc]

private theorem integral_sq_centered_smoothedCircularArcCount_le {β : ℝ} (hβ : 0 < β)
    {N M : ℕ} (hM : 0 < M) (hMN : 4 * M ≤ N) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    (∫ θ : Fin N → CircularAngle,
      (smoothedCircularArcCount M ℓ θ - (N : ℝ) * (ℓ / (2 * Real.pi))) ^ 2
      ∂circularAngleLaw β N) ≤ 16 / β * Real.log (1 + (2 * M : ℕ) * (ℓ / (2 * Real.pi))) := by
  let x := ℓ / (2 * Real.pi)
  have hx : 0 ≤ x := by positivity
  let a := smoothedArcFourierCoeff M ℓ
  let d := 2 * M
  let s := (circularFrequencyBand d).erase 0
  have hz : (0 : ℤ) ∈ circularFrequencyBand d := mem_circularFrequencyBand.mpr (by simp)
  have hSpec (θ : Fin N → CircularAngle) :
      ((smoothedCircularArcCount M ℓ θ - (N : ℝ) * x : ℝ) : ℂ) =
        ∑ m ∈ s, a m * circularMode m θ := by
    rw [Complex.ofReal_sub, smoothedCircularArcCount_fourier hM, ←
      Finset.sum_erase_add (circularFrequencyBand d) (fun m => a m * circularMode m θ) hz]
    have ha₀ : a 0 = (x : ℂ) := smoothedArcFourierCoeff_zero hM hℓ hℓT
    rw [ha₀, circularMode_zero, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hSq (θ : Fin N → CircularAngle) :
      (smoothedCircularArcCount M ℓ θ - (N : ℝ) * x) ^ 2 =
        ‖∑ m ∈ s, a m * circularMode m θ‖ ^ 2 := by
    rw [← hSpec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫ θ : Fin N → CircularAngle,
    (smoothedCircularArcCount M ℓ θ - (N : ℝ) * x) ^ 2 ∂circularAngleLaw β N) ≤ _
  simp_rw [hSq]
  rw [integral_sq_circularModes hβ]
  let g (j : ℕ) : ℝ := x / (1 + (j : ℝ) * x)
  have hTerm (m : ℤ) (hm : m ∈ s) :
      ‖a m‖ ^ 2 * (∫ θ, ‖circularMode m θ‖ ^ 2 ∂circularAngleLaw β N) ≤ 8 / β * g m.natAbs := by
    obtain ⟨hm₀, hmD⟩ := Finset.mem_erase.mp hm
    have hmA : m.natAbs ≤ d := mem_circularFrequencyBand.mp hmD
    have hmN : 2 * m.natAbs ≤ N := by dsimp only [d] at hmA; omega
    have hp : 0 < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm₀
    have ha : ‖a m‖ ≤ min x (m.natAbs : ℝ)⁻¹ := norm_smoothedArcFourierCoeff_le hM hℓ hℓT hm₀
    have hMo := circularMode_secondMoment_le hβ m hm₀ hmN
    calc
      _ ≤ (min x (m.natAbs : ℝ)⁻¹) ^ 2 * (4 * (m.natAbs : ℝ) / β) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hMo
          (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ = (4 / β) * ((m.natAbs : ℝ) * (min x (m.natAbs : ℝ)⁻¹) ^ 2) := by ring
      _ ≤ (4 / β) * (2 * g m.natAbs) :=
        mul_le_mul_of_nonneg_left (frequency_min_weight_le hx hp) (by positivity)
      _ = _ := by ring
  have hG : ∀ j, 0 ≤ g j := by intro j; dsimp only [g]; positivity
  calc
    _ ≤ ∑ m ∈ s, 8 / β * g m.natAbs := Finset.sum_le_sum hTerm
    _ ≤ (8 / β) * (2 * ∑ j ∈ Finset.range d, g (j + 1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_natAbs_frequencyBand_erase_le d g hG) (by positivity)
    _ = (16 / β) * ∑ j ∈ Finset.range d, g (j + 1) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [g, Nat.cast_add, Nat.cast_one] using sum_weighted_inv_le_log d hx

private theorem integrable_sq_sub_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, f x ∈ Icc (0 : ℝ) B) (hG : ∀ x, g x ∈ Icc (0 : ℝ) B) :
    Integrable (fun x => (f x - g x) ^ 2) μ := by
  have h := ((hf.sub hg).pow_const 2).aestronglyMeasurable (μ := μ)
  apply Integrable.of_bound h (B ^ 2)
  exact Eventually.of_forall fun x => by
    change ‖(f x - g x) ^ 2‖ ≤ B ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hB, abs_le]
    constructor <;> linarith [(hF x).1, (hF x).2, (hG x).1, (hG x).2]

def circularArcVarianceConstant (β : ℝ) : ℝ :=
  (64 + 2 * ((4 * (16 * (64 + 12 / β))) * (1 + 32 * (1 + Real.pi ^ 4)))) / Real.log 2 + 32 / β

private theorem circularArcVarianceConstant_nonneg {β : ℝ} (hβ : 0 < β) :
    0 ≤ circularArcVarianceConstant β := by
  unfold circularArcVarianceConstant
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- A finite CβE arc count in radians has variance of order log(2+Nℓ). -/
theorem integral_sq_centered_circularArcCount_le {β : ℝ} (hβ : 0 < β) (N : ℕ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓT : ℓ ≤ 2 * Real.pi) :
    (∫ θ : Fin N → CircularAngle, (circularArcCount ℓ θ - (N : ℝ) * (ℓ / (2 * Real.pi))) ^ 2
      ∂circularAngleLaw β N) ≤ circularArcVarianceConstant β * Real.log (2 + (N : ℝ) * ℓ) := by
  let μ := circularAngleLaw β N
  let : IsProbabilityMeasure μ := circularAngleLaw_probability hβ N
  let x := ℓ / (2 * Real.pi)
  let u := (N : ℝ) * x
  have hx : 0 ≤ x := by positivity
  have hu : u ∈ Icc 0 (N : ℝ) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hx,
      mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one Real.two_pi_pos).mpr hℓT)⟩
  let A (θ : Fin N → CircularAngle) := circularArcCount ℓ θ
  have hA : Measurable A := measurable_circularArcCount ℓ
  have hAB (θ : Fin N → CircularAngle) : A θ ∈ Icc 0 (N : ℝ) :=
    ⟨circularArcCount_nonneg _ _, circularArcCount_le _ _⟩
  have hI : Integrable (fun θ => (A θ - u) ^ 2) μ :=
    integrable_sq_sub_of_bounded hA measurable_const (Nat.cast_nonneg _) hAB (fun _ => hu)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog₂ : Real.log 2 ≤ Real.log (2 + (N : ℝ) * ℓ) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hℓ))
  have hsmallTop : 64 ≤ circularArcVarianceConstant β * Real.log (2 + (N : ℝ) * ℓ) := by
    calc
      _ = (64 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (64 / Real.log 2) * Real.log (2 + (N : ℝ) * ℓ) :=
        mul_le_mul_of_nonneg_left hLog₂ (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hLog.le.trans hLog₂)
        unfold circularArcVarianceConstant
        refine le_trans (div_le_div_of_nonneg_right ?_ hLog.le) (le_add_of_nonneg_right (by positivity))
        exact le_add_of_nonneg_right (by positivity)
  change (∫ θ, (A θ - u) ^ 2 ∂μ) ≤ _
  by_cases hN : N < 4
  · have hTop : ((N : ℝ) ^ 2) ≤ 64 := by
      have hN' : (N : ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
      nlinarith [sq_nonneg ((N : ℝ) - 8)]
    calc
      _ ≤ ∫ _ : Fin N → CircularAngle, (N : ℝ) ^ 2 ∂μ := by
        apply integral_mono hI (integrable_const _)
        intro θ
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), abs_le]
        exact ⟨by linarith [(hAB θ).1, hu.2], by linarith [(hAB θ).2, hu.1]⟩
      _ = (N : ℝ) ^ 2 := by simp [integral_const]
      _ ≤ _ := hTop.trans hsmallTop
  · let M := N / 4
    have hM : 0 < M := by dsimp only [M]; omega
    have hMN : 4 * M ≤ N := by dsimp only [M]; omega
    have hNM : N ≤ 8 * M := by dsimp only [M] at hM ⊢; omega
    let B := smoothedCircularArcCount (N := N) M ℓ
    have hB : Measurable B := measurable_smoothedCircularArcCount hM ℓ
    have hBB (θ : Fin N → CircularAngle) : B θ ∈ Icc 0 (N : ℝ) :=
      ⟨smoothedCircularArcCount_nonneg _ _, smoothedCircularArcCount_le hM _ _⟩
    have hI₁ : Integrable (fun θ => (A θ - B θ) ^ 2) μ :=
      integrable_sq_sub_of_bounded hA hB (Nat.cast_nonneg _) hAB hBB
    have hI₂ : Integrable (fun θ => (B θ - u) ^ 2) μ :=
      integrable_sq_sub_of_bounded hB measurable_const (Nat.cast_nonneg _) hBB (fun _ => hu)
    have hErr := integral_sq_circularArcCount_sub_smoothed_le hβ hM (show 2 * M ≤ N by omega) hNM hℓ hℓT
    have hSpec := integral_sq_centered_smoothedCircularArcCount_le hβ hM hMN hℓ hℓT
    let E : ℝ := (4 * (16 * (64 + 12 / β))) * (1 + 32 * (1 + Real.pi ^ 4))
    have hE : 0 ≤ E := by positivity
    have hf : Real.log (1 + (2 * M : ℕ) * x) ≤ Real.log (2 + (N : ℝ) * ℓ) := by
      apply Real.log_le_log (by positivity)
      have hM' : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * M ≤ N by omega)
      have hxℓ : x ≤ ℓ := div_le_self hℓ (by linarith [Real.two_le_pi])
      nlinarith [mul_le_mul hM' hxℓ hx (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
    calc
      _ ≤ ∫ θ, 2 * ((A θ - B θ) ^ 2 + (B θ - u) ^ 2) ∂μ := by
        apply integral_mono hI ((hI₁.add hI₂).const_mul _)
        intro θ
        dsimp only [Pi.add_apply]
        have he : A θ - u = (A θ - B θ) + (B θ - u) := by ring
        rw [he]
        exact add_sq_le
      _ = 2 * ((∫ θ, (A θ - B θ) ^ 2 ∂μ) + ∫ θ, (B θ - u) ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add hI₁ hI₂]
      _ ≤ 2 * (E + 16 / β * Real.log (1 + (2 * M : ℕ) * x)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hErr hSpec) (by norm_num)
      _ ≤ 2 * (E + 16 / β * Real.log (2 + (N : ℝ) * ℓ)) := by gcongr
      _ ≤ _ := by
        have hCe : 2 * E ≤ (64 + 2 * E) / Real.log 2 * Real.log (2 + (N : ℝ) * ℓ) := by
          calc
            _ ≤ 64 + 2 * E := by linarith
            _ = (64 + 2 * E) / Real.log 2 * Real.log 2 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hLog₂ (div_nonneg (by positivity) hLog.le)
        unfold circularArcVarianceConstant
        change _ ≤ ((64 + 2 * E) / Real.log 2 + 32 / β) * Real.log (2 + (N : ℝ) * ℓ)
        linarith [show
          2 * (E + 16 / β * Real.log (2 + (N : ℝ) * ℓ)) =
            2 * E + 32 / β * Real.log (2 + (N : ℝ) * ℓ) by ring,
          show ((64 + 2 * E) / Real.log 2 + 32 / β) * Real.log (2 + (N : ℝ) * ℓ) =
            (64 + 2 * E) / Real.log 2 * Real.log (2 + (N : ℝ) * ℓ) +
              32 / β * Real.log (2 + (N : ℝ) * ℓ) by ring]

private theorem real_count_ofTuple_sum {N : ℕ} (x : Fin N → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ((Configuration.ofTuple x).count B : ℝ) = ∑ i, if x i ∈ B then (1 : ℝ) else 0 := by
  have h := congrArg ENNReal.toReal ((Configuration.ofTuple x).measure_eq_count hB hb)
  simp only [ENNReal.toReal_natCast] at h
  rw [← h]
  change ((∑ i, Measure.dirac (x i)) B).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply' _ hB, hi]

private theorem ae_labelledCircularLaw_avoid (β : ℝ) (N : ℕ) (a : ℝ) :
    ∀ᵐ θ ∂labelledCircularLaw β N, ∀ i, θ i ≠ a := by
  apply (labelledCircularLaw_absolutelyContinuous β N).ae_le
  apply ae_all_iff.mpr
  intro i
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) := uniformOn_probability circularAngleWindow
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin N => uniformOn (Ico (-Real.pi) Real.pi)) (i := i)).eventually
      ((uniformOn (Ico (-Real.pi) Real.pi)).ae_ne a)

/-- The quotient-arc statistic and the original closed angular count agree
almost surely, including at the endpoints of the fundamental cell. -/
theorem ae_labelledCircularLaw_circularArcCount (β : ℝ) (N : ℕ) (ℓ : ℝ) :
    ∀ᵐ θ ∂labelledCircularLaw β N,
      ((Configuration.ofTuple θ).count (Icc (-Real.pi) (-Real.pi + ℓ)) : ℝ) =
        circularArcCount ℓ (rotateCircularAngles (Real.pi : CircularAngle) (circularQuotientTuple N θ)) := by
  filter_upwards [ae_labelledCircularLaw_mem β N,
    ae_labelledCircularLaw_avoid β N (-Real.pi + ℓ)] with θ hθ hAvoid
  rw [real_count_ofTuple_sum θ measurableSet_Icc (Metric.isBounded_Icc _ _), circularArcCount]
  apply sum_congr rfl
  intro i _
  have hRep : Real.pi + θ i ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    have hi := hθ i
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hMem : θ i ∈ Icc (-Real.pi) (-Real.pi + ℓ) ↔ Real.pi + θ i < ℓ := by
    rw [Set.mem_Icc]
    constructor
    · intro hi
      have hlt := lt_of_le_of_ne hi.2 (hAvoid i)
      linarith
    · intro hi
      exact ⟨(hθ i).1, by linarith⟩
  rw [rotateCircularAngles, circularQuotientTuple, ← AddCircle.coe_add,
    circularArcMark_coe hRep, hMem]

/-- The angular variance input in (37) follows from the low-mode Jack
estimate, with no high-mode moment assumption. -/
theorem angularCircularVarianceBound_cbeta {β : ℝ} (hβ : 0 < β) :
    AngularCircularVarianceBound β := by
  refine ⟨circularArcVarianceConstant β, circularArcVarianceConstant_nonneg hβ, ?_⟩
  intro N hN u hu
  let L := 2 * Real.pi * u / (N : ℝ)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 0 ≤ L := div_nonneg (mul_nonneg Real.two_pi_pos.le hu.1) hN'.le
  have hLT : L ≤ 2 * Real.pi := by
    apply (div_le_iff₀ hN').mpr
    exact mul_le_mul_of_nonneg_left hu.2 Real.two_pi_pos.le
  have hMean : (N : ℝ) * (L / (2 * Real.pi)) = u := by
    dsimp only [L]
    field_simp
  have hLength : (N : ℝ) * L = 2 * Real.pi * u := by
    dsimp only [L]
    field_simp
  have hVar := integral_sq_centered_circularArcCount_le hβ N hL hLT
  rw [hMean, hLength] at hVar
  rw [periodicGibbs_cumulative_variance_eq_labelledAngular β hN]
  let f (θ : Fin N → CircularAngle) : ℝ≥0∞ :=
    ENNReal.ofReal ((circularArcCount L θ - u) ^ 2)
  have hF : Measurable f := (((measurable_circularArcCount L).sub_const u).pow_const 2).ennreal_ofReal
  have hR : Measurable (rotateCircularAngles (N := N) (Real.pi : CircularAngle)) :=
    (continuous_rotateCircularAngles _).measurable
  have hI : Integrable (fun θ : Fin N → CircularAngle => (circularArcCount L θ - u) ^ 2)
      (circularAngleLaw β N) := by
    let : IsProbabilityMeasure (circularAngleLaw β N) := circularAngleLaw_probability hβ N
    exact integrable_sq_sub_of_bounded (measurable_circularArcCount L) measurable_const
      (Nat.cast_nonneg _) (fun θ => ⟨circularArcCount_nonneg L θ, circularArcCount_le L θ⟩)
      (fun _ => hu)
  calc
    _ = ∫⁻ θ, f (rotateCircularAngles (Real.pi : CircularAngle) (circularQuotientTuple N θ)) ∂labelledCircularLaw β N := by
      apply lintegral_congr_ae
      filter_upwards [ae_labelledCircularLaw_circularArcCount β N L] with θ hθ
      exact congrArg (fun z : ℝ => ENNReal.ofReal ((z - u) ^ 2)) hθ
    _ = ∫⁻ θ, f θ ∂circularAngleLaw β N := by
      calc
        _ = ∫⁻ θ, f (rotateCircularAngles (Real.pi : CircularAngle) θ) ∂circularAngleLaw β N :=
          (lintegral_map (μ := labelledCircularLaw β N) (hF.comp hR)
            (measurable_circularQuotientTuple N)).symm
        _ = _ := by rw [← lintegral_map hF hR, circularAngleLaw_rotation_invariant]
    _ = ENNReal.ofReal (∫ θ, (circularArcCount L θ - u) ^ 2 ∂circularAngleLaw β N) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hVar

end

end SineBetaDLR

end
