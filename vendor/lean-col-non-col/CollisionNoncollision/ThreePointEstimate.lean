module

public import CollisionNoncollision.TwoPointEstimate
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Scalar triangular estimates for Assiotis–Suzuki, arXiv:2607.22333v1,
(2.13). The singular term is split on `0 < v < u < √ε`, first at `u = ε`.
The logarithmic factor above `ε` is bounded uniformly by `|log ε| / 2`. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- Symmetry reduction of a continuous square integral to its lower triangle.
The boundary diagonal has zero Lebesgue measure. -/
theorem integral_square_eq_twice_triangle {r : ℝ} (hr : 0 ≤ r)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hsym : ∀ u v : ℝ, F (u, v) = F (v, u)) :
    (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, F (u, v)) =
      2 * ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..u, F (u, v) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 r)
  let lo : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator F
  let hi : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 < p.2}.indicator F
  have hFi : Integrable F (μ.prod μ) := by
    have hc : IntegrableOn F (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r) (volume.prod volume) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hioc := hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simpa only [μ, IntegrableOn, Measure.prod_restrict] using hioc
  have hlo : Integrable lo (μ.prod μ) := hFi.indicator (measurableSet_le measurable_snd measurable_fst)
  have hhi : Integrable hi (μ.prod μ) := hFi.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hsum : F = fun p => lo p + hi p := by
    funext p
    by_cases hp : p.2 ≤ p.1
    · simp [lo, hi, hp, not_lt.mpr hp]
    · simp [lo, hi, hp, lt_of_not_ge hp]
  have hlower : (∫ p, lo p ∂μ.prod μ) =
      ∫ u in Ioc (0 : ℝ) r, ∫ v in (0 : ℝ)..u, F (u, v) := by
    rw [integral_prod lo hlo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change (∫ v in Ioc (0 : ℝ) r, (Iic u).indicator (fun v => F (u, v)) v) = _
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hu.2,
      intervalIntegral.integral_of_le hu.1.le]
  have hupper : (∫ p, hi p ∂μ.prod μ) =
      ∫ u in Ioc (0 : ℝ) r, ∫ v in (0 : ℝ)..u, F (u, v) := by
    rw [integral_prod_symm hi hhi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have heq : (fun v : ℝ => hi (v, u)) = (Iio u).indicator (fun v => F (u, v)) := by
      funext v
      by_cases hv : v < u <;> simp [hi, hv, hsym]
    change (∫ v in Ioc (0 : ℝ) r, hi (v, u)) = _
    rw [heq, setIntegral_indicator measurableSet_Iio]
    have hinter : Ioc (0 : ℝ) r ∩ Iio u = Ioo 0 u := by
      ext v
      constructor
      · rintro ⟨hv, hvu⟩
        exact ⟨hv.1, hvu⟩
      · intro hv
        exact ⟨⟨hv.1, hv.2.le.trans hu.2⟩, hv.2⟩
    rw [hinter, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hu.1.le]
  simp_rw [intervalIntegral.integral_of_le hr]
  rw [← integral_prod F hFi]
  conv_lhs => rw [hsum, integral_add hlo hhi]
  rw [hlower, hupper]
  ring

/-- Even reflection of a continuous integrand from a positive interval. -/
theorem integral_abs_symmetric {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ t in -r..r, f |t|) = 2 * ∫ t in (0 : ℝ)..r, f t := by
  have hc : Continuous (fun t : ℝ => f |t|) := hf.comp continuous_abs
  have hn : (∫ t in -r..(0 : ℝ), f |t|) = ∫ t in (0 : ℝ)..r, f |t| := by
    simpa only [neg_zero, abs_neg] using
      (intervalIntegral.integral_comp_neg (fun t : ℝ => f |t|) (a := 0) (b := r)).symm
  have hp : (∫ t in (0 : ℝ)..r, f |t|) = ∫ t in (0 : ℝ)..r, f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    dsimp only
    rw [abs_of_nonneg ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r), hn, hp]
  ring

/-- Reflection of a positive square into the signed square in (2.13). -/
theorem integral_abs_square {r : ℝ} (hr : 0 ≤ r) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) :
    (∫ u in -r..r, ∫ v in -r..r, F (|u|, |v|)) =
      4 * ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, F (u, v) := by
  have hinner (u : ℝ) : (∫ v in -r..r, F (|u|, |v|)) =
      2 * ∫ v in (0 : ℝ)..r, F (|u|, v) :=
    integral_abs_symmetric hr (hF.comp (continuous_const.prodMk continuous_id))
  have hc : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..r, F (u, v)) := by
    have hp := continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun u v : ℝ => F (u, v)) hF (isCompact_Icc (a := (0 : ℝ)) (b := r))
    simpa only [intervalIntegral.integral_of_le hr, integral_Icc_eq_integral_Ioc] using hp
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_abs_symmetric hr hc]
  ring

/-- The inner integral in the triangular reduction of (2.13). -/
def reciprocalMaxPrimitive (ε u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, 1 / max v ε

/-- The singular triangular contribution before its fixed symmetry constant. -/
def threePointSingularTriangle (α ε : ℝ) : ℝ :=
  1 / |Real.log ε| ^ 2 *
    ∫ u in (0 : ℝ)..Real.sqrt ε,
      u ^ α / max u ε * reciprocalMaxPrimitive ε u

private theorem reciprocalMax_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun v : ℝ => 1 / max v ε) := by
  apply continuous_const.div (continuous_id.max continuous_const)
  intro v
  exact ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _))

private theorem reciprocalMaxPrimitive_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (reciprocalMaxPrimitive ε) := by
  exact intervalIntegral.continuous_primitive
    (fun a b => (reciprocalMax_continuous hε).intervalIntegrable a b) 0

/-- Below `ε`, the inner integral is exactly linear. -/
theorem reciprocalMaxPrimitive_eq_small {ε u : ℝ} (_hε : 0 < ε)
    (hu : 0 ≤ u) (huε : u ≤ ε) : reciprocalMaxPrimitive ε u = u / ε := by
  unfold reciprocalMaxPrimitive
  have heq : (∫ v in (0 : ℝ)..u, 1 / max v ε) = ∫ v in (0 : ℝ)..u, 1 / ε := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu] at hv
    dsimp only
    rw [max_eq_right (hv.2.trans huε)]
  rw [heq, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Above `ε`, the inner integral has the logarithmic value in the source. -/
theorem reciprocalMaxPrimitive_eq_large {ε u : ℝ} (hε : 0 < ε)
    (hεu : ε ≤ u) : reciprocalMaxPrimitive ε u = 1 + Real.log (u / ε) := by
  have hc := reciprocalMax_continuous hε
  rw [reciprocalMaxPrimitive, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε u)]
  have hs : (∫ v in (0 : ℝ)..ε, 1 / max v ε) = 1 := by
    change reciprocalMaxPrimitive ε ε = 1
    rw [reciprocalMaxPrimitive_eq_small hε hε.le le_rfl]
    exact div_self hε.ne'
  rw [hs]
  congr 1
  rw [← integral_inv_of_pos hε (lt_of_lt_of_le hε hεu)]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hεu] at hv
  dsimp only
  rw [max_eq_left hv.1, one_div]

/-- Uniform control of the logarithm throughout the upper triangular interval. -/
theorem log_gap_div_scale_le {ε u : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hεu : ε ≤ u) (hu : u ≤ Real.sqrt ε) :
    Real.log (u / ε) ≤ |Real.log ε| / 2 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h := Real.log_le_log (div_pos (lt_of_lt_of_le hε hεu) hε)
    ((div_le_div_iff_of_pos_right hε).mpr hu)
  rw [Real.log_div hs.ne' hε.ne', Real.log_sqrt hε.le] at h
  rw [abs_of_neg (Real.log_neg hε hε1)]
  linarith

/-- Exact power integral for the part `0 < u < ε`. -/
theorem threePointTriangle_small_integral {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    (∫ u in (0 : ℝ)..ε, u ^ α / ε * (u / ε)) = ε ^ α / (α + 2) := by
  have heq : (∫ u in (0 : ℝ)..ε, u ^ α / ε * (u / ε)) =
      ∫ u in (0 : ℝ)..ε, u ^ (α + 1) / ε ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    by_cases hu0 : u = 0
    · simp [hu0, Real.zero_rpow (by positivity : α + 1 ≠ 0)]
    · rw [Real.rpow_add_one hu0]
      ring
  rw [heq, intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith))]
  have hr : ε ^ (α + 1 + 1) = ε ^ α * ε ^ 2 := by
    rw [show α + 1 + 1 = α + 2 by ring, Real.rpow_add hε, Real.rpow_two]
  rw [Real.zero_rpow (by positivity : α + 1 + 1 ≠ 0), sub_zero, hr]
  field_simp
  ring

/-- Antiderivative bound for the part `ε < u < √ε`, using the uniform log bound. -/
theorem threePointTriangle_large_integral_le {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ u in ε..Real.sqrt ε, u ^ (α - 1) * (1 + Real.log (u / ε))) ≤
      (1 + |Real.log ε| / 2) * ((Real.sqrt ε) ^ α - ε ^ α) / α := by
  have hepssqrt : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have hnonzero : (0 : ℝ) ∉ uIcc ε (Real.sqrt ε) :=
    notMem_uIcc_of_lt hε (Real.sqrt_pos.mpr hε)
  have hpow : IntervalIntegrable (fun u : ℝ => u ^ (α - 1)) volume ε (Real.sqrt ε) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hnonzero)
  have hlog : ContinuousOn (fun u : ℝ => Real.log (u / ε)) (uIcc ε (Real.sqrt ε)) := by
    apply ContinuousOn.log (continuousOn_id.div_const ε)
    intro u hu
    rw [uIcc_of_le hepssqrt] at hu
    exact ne_of_gt (div_pos (lt_of_lt_of_le hε hu.1) hε)
  have hleft : IntervalIntegrable
      (fun u : ℝ => u ^ (α - 1) * (1 + Real.log (u / ε))) volume ε (Real.sqrt ε) :=
    hpow.mul_continuousOn (continuousOn_const.add hlog)
  have hb := intervalIntegral.integral_mono_on hepssqrt hleft
    (hpow.const_mul (1 + |Real.log ε| / 2)) (fun u hu => by
      have hl := log_gap_div_scale_le hε hε1 hu.1 hu.2
      have hp := Real.rpow_nonneg (lt_of_lt_of_le hε hu.1).le (α - 1)
      nlinarith [mul_le_mul_of_nonneg_left hl hp])
  calc
    _ ≤ ∫ u in ε..Real.sqrt ε, (1 + |Real.log ε| / 2) * u ^ (α - 1) := by
      simpa only [mul_comm] using hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel]
      ring

private theorem threePointTriangle_integrand_continuous {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    Continuous (fun u : ℝ => u ^ α / max u ε * reciprocalMaxPrimitive ε u) := by
  apply Continuous.mul _ (reciprocalMaxPrimitive_continuous hε)
  apply (Real.continuous_rpow_const hα.le).div (continuous_id.max continuous_const)
  intro u
  exact ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _))

/-- Exact triangular split into the power part and the logarithmic part. -/
theorem threePointSingularTriangle_split {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    threePointSingularTriangle α ε = 1 / |Real.log ε| ^ 2 *
      (ε ^ α / (α + 2) +
        ∫ u in ε..Real.sqrt ε, u ^ (α - 1) * (1 + Real.log (u / ε))) := by
  have hc := threePointTriangle_integrand_continuous hα hε
  have hepssqrt : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [threePointSingularTriangle, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε (Real.sqrt ε))]
  congr 2
  · rw [← threePointTriangle_small_integral hα hε]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hε.le] at hu
    dsimp only
    rw [max_eq_right hu.2, reciprocalMaxPrimitive_eq_small hε hu.1 hu.2]
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hepssqrt] at hu
    dsimp only
    rw [max_eq_left hu.1, reciprocalMaxPrimitive_eq_large hε hu.1,
      Real.rpow_sub_one (ne_of_gt (lt_of_lt_of_le hε hu.1))]

/-- Quantitative upper bound for the singular triangle in (2.13). -/
theorem threePointSingularTriangle_le {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    threePointSingularTriangle α ε ≤ 1 / |Real.log ε| ^ 2 *
      (ε ^ α / (α + 2) +
        (1 + |Real.log ε| / 2) * ((Real.sqrt ε) ^ α - ε ^ α) / α) := by
  rw [threePointSingularTriangle_split hα hε hε1]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (threePointTriangle_large_integral_le hα hε hε1) _)
    (by positivity)

/-- The explicit bound obtained from the two parts of the source triangle. -/
def threePointTriangleUpperBound (α ε : ℝ) : ℝ :=
  1 / |Real.log ε| ^ 2 *
    (ε ^ α / (α + 2) +
      (1 + |Real.log ε| / 2) * ((Real.sqrt ε) ^ α - ε ^ α) / α)

/-- Every term in the triangular upper bound vanishes for a positive exponent. -/
theorem threePointTriangleUpperBound_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (threePointTriangleUpperBound α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ => ε ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne'] using he.rpow_const (Or.inr hα.le)
  have hsp : Tendsto (fun ε : ℝ => (Real.sqrt ε) ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.zero_rpow hα.ne'] using
      he.sqrt.rpow_const (Or.inr hα.le)
  have hi : Tendsto (fun ε : ℝ => 1 / |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, one_div, abs_inv, abs_zero] using
      (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).abs
  have ht := ((hi.pow 2).mul (hp.div_const (α + 2))).add
    (((hi.pow 2).add (hi.div_const 2)).mul ((hsp.sub hp).div_const α))
  have heq : threePointTriangleUpperBound α =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (1 / |Real.log ε|) ^ 2 * (ε ^ α / (α + 2)) +
        ((1 / |Real.log ε|) ^ 2 + (1 / |Real.log ε|) / 2) *
          (((Real.sqrt ε) ^ α - ε ^ α) / α)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    have hlog : |Real.log ε| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hε hε1).ne
    unfold threePointTriangleUpperBound
    field_simp
  simpa using ht.congr' heq.symm

/-- Decay of the potentially singular triangular term in (2.13). -/
theorem threePointSingularTriangle_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (threePointSingularTriangle α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero' _ _ (threePointTriangleUpperBound_tendsto_zero hα)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg (Real.sqrt_nonneg ε)
    intro u hu
    apply mul_nonneg (div_nonneg (Real.rpow_nonneg hu.1 _)
      (le_trans hε.le (le_max_right _ _)))
    apply intervalIntegral.integral_nonneg hu.1
    intro v _
    exact div_nonneg zero_le_one (le_trans hε.le (le_max_right _ _))
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact threePointSingularTriangle_le hα hε hε1

private theorem threePointProfile_continuous {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (twoPointProfile ε) := by
  unfold twoPointProfile
  apply continuous_const.add
  apply continuous_const.div (continuous_const.mul (continuous_id.max continuous_const))
  intro t
  exact mul_ne_zero (abs_ne_zero.mpr (Real.log_neg hε hε1).ne)
    (ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε)))

/-- Primitive of the full positive-gap profile. -/
theorem twoPointProfile_primitive {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) (u : ℝ) :
    (∫ v in (0 : ℝ)..u, twoPointProfile ε v) =
      u + (1 / |Real.log ε|) * reciprocalMaxPrimitive ε u := by
  have heq : twoPointProfile ε = fun v =>
      1 + (1 / |Real.log ε|) * (1 / max v ε) := by
    funext v
    unfold twoPointProfile
    ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
    (((reciprocalMax_continuous hε).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [sub_zero, smul_eq_mul, mul_one]
  rfl

private theorem reciprocalMaxPrimitive_nonneg {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    0 ≤ reciprocalMaxPrimitive ε u := by
  apply intervalIntegral.integral_nonneg hu
  intro v _
  exact div_nonneg zero_le_one (le_trans hε.le (le_max_right _ _))

/-- Uniform bound for the inner primitive on the complete source triangle. -/
theorem reciprocalMaxPrimitive_le {ε u : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hu : 0 ≤ u) (hur : u ≤ Real.sqrt ε) :
    reciprocalMaxPrimitive ε u ≤ 1 + |Real.log ε| / 2 := by
  by_cases hsmall : u ≤ ε
  · rw [reciprocalMaxPrimitive_eq_small hε hu hsmall]
    have : u / ε ≤ 1 := (div_le_one hε).mpr hsmall
    have : 0 ≤ |Real.log ε| := abs_nonneg _
    linarith
  · rw [reciprocalMaxPrimitive_eq_large hε (le_of_not_ge hsmall)]
    linarith [log_gap_div_scale_le hε hε1 (le_of_not_ge hsmall) hur]

/-- Full positive-gap profile over the lower triangle. -/
def threePointProfileTriangle (α ε : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Real.sqrt ε,
    u ^ α * twoPointProfile ε u * ∫ v in (0 : ℝ)..u, twoPointProfile ε v

/-- Positive-quadrant version of the two-variable profile integral in (2.13). -/
def threePointProfileEnergy (α ε : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Real.sqrt ε, ∫ v in (0 : ℝ)..Real.sqrt ε,
    twoPointProfile ε u * twoPointProfile ε v * (max u v) ^ α

/-- Exact symmetry reduction of the positive square to the source triangle. -/
theorem threePointProfileEnergy_eq_triangle {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    threePointProfileEnergy α ε = 2 * threePointProfileTriangle α ε := by
  have hp := threePointProfile_continuous hε hε1
  have hk : Continuous (fun p : ℝ × ℝ =>
      twoPointProfile ε p.1 * twoPointProfile ε p.2 * (max p.1 p.2) ^ α) :=
    ((hp.comp continuous_fst).mul (hp.comp continuous_snd)).mul
      ((continuous_fst.max continuous_snd).rpow_const (fun _ => Or.inr hα.le))
  rw [threePointProfileEnergy, integral_square_eq_twice_triangle (Real.sqrt_nonneg ε) hk
    (fun u v => by rw [max_comm u v]; ring)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (Real.sqrt_nonneg ε)] at hu
  dsimp only
  have hinner : (∫ v in (0 : ℝ)..u,
      twoPointProfile ε u * twoPointProfile ε v * (max u v) ^ α) =
      ∫ v in (0 : ℝ)..u, (u ^ α * twoPointProfile ε u) * twoPointProfile ε v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.1] at hv
    dsimp only
    rw [max_eq_left hv.2]
    ring
  rw [hinner, intervalIntegral.integral_const_mul]

/-- Integrating the nonsingular terms gives power antiderivatives; the final
term is exactly the singular triangle already split at `ε`. -/
theorem threePointProfileTriangle_le {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    threePointProfileTriangle α ε ≤
      (Real.sqrt ε) ^ (α + 2) / (α + 2) +
        (2 / |Real.log ε| + 1 / 2) * ((Real.sqrt ε) ^ (α + 1) / (α + 1)) +
        threePointSingularTriangle α ε := by
  let q := 1 / |Real.log ε|
  let k := fun u : ℝ => u ^ α / max u ε * reciprocalMaxPrimitive ε u
  have hL : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcp := threePointProfile_continuous hε hε1
  have hprim : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, twoPointProfile ε v) :=
    intervalIntegral.continuous_primitive (fun a b => hcp.intervalIntegrable a b) 0
  have hc1 : Continuous (fun u : ℝ => u ^ (α + 1)) :=
    Real.continuous_rpow_const (by positivity)
  have hc2 : Continuous (fun u : ℝ => (2 * q + 1 / 2) * u ^ α) :=
    continuous_const.mul (Real.continuous_rpow_const hα.le)
  have hck : Continuous k := threePointTriangle_integrand_continuous hα hε
  have hc3 : Continuous (fun u : ℝ => q ^ 2 * k u) := continuous_const.mul hck
  have hbound : threePointProfileTriangle α ε ≤
      ∫ u in (0 : ℝ)..Real.sqrt ε,
        (u ^ (α + 1) + (2 * q + 1 / 2) * u ^ α) + q ^ 2 * k u := by
    apply intervalIntegral.integral_mono_on (Real.sqrt_nonneg ε)
      ((((Real.continuous_rpow_const hα.le).mul hcp).mul hprim).intervalIntegrable _ _)
      (((hc1.add hc2).add hc3).intervalIntegrable _ _)
    intro u hu
    have hpow : 0 ≤ u ^ α := Real.rpow_nonneg hu.1 _
    have hm : 0 < max u ε := lt_of_lt_of_le hε (le_max_right _ _)
    have hratio : u / max u ε ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
    have hI := reciprocalMaxPrimitive_le hε hε1 hu.1 hu.2
    have hqI : q * reciprocalMaxPrimitive ε u ≤ q + 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hI hq
      have halg : q * (1 + |Real.log ε| / 2) = q + 1 / 2 := by
        dsimp [q]
        field_simp
      linarith
    have hpower : u ^ (α + 1) = u ^ α * u := by
      by_cases hu0 : u = 0
      · simp [hu0, Real.zero_rpow (by positivity : α + 1 ≠ 0)]
      · exact Real.rpow_add_one hu0 α
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [twoPointProfile_primitive hε hε1]
    change u ^ α * (1 + 1 / (|Real.log ε| * max u ε)) *
      (u + q * reciprocalMaxPrimitive ε u) ≤ _
    have hprof : 1 / (|Real.log ε| * max u ε) = q / max u ε := by
      dsimp [q]
      ring
    rw [hprof, hpower]
    dsimp only [k]
    simp only [div_eq_mul_inv] at hratio ⊢
    nlinarith [mul_le_mul_of_nonneg_left hqI hpow,
      mul_le_mul_of_nonneg_left hratio (mul_nonneg hq hpow)]
  refine hbound.trans_eq ?_
  have hadd1 := intervalIntegral.integral_add
    (f := fun u : ℝ => u ^ (α + 1) + (2 * q + 1 / 2) * u ^ α)
    (g := fun u : ℝ => q ^ 2 * k u)
    ((hc1.add hc2).intervalIntegrable (μ := volume) 0 (Real.sqrt ε))
    (hc3.intervalIntegrable 0 (Real.sqrt ε))
  have hadd2 := intervalIntegral.integral_add
    (f := fun u : ℝ => u ^ (α + 1))
    (g := fun u : ℝ => (2 * q + 1 / 2) * u ^ α)
    (hc1.intervalIntegrable (μ := volume) 0 (Real.sqrt ε))
    (hc2.intervalIntegrable 0 (Real.sqrt ε))
  rw [hadd1, hadd2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by positivity : α + 1 + 1 ≠ 0),
    Real.zero_rpow (by positivity : α + 1 ≠ 0)]
  simp only [sub_zero]
  change _ = _ + _ + (1 / |Real.log ε| ^ 2) * ∫ u in (0 : ℝ)..Real.sqrt ε, k u
  have halpha : α + 1 + 1 = α + 2 := by ring
  rw [halpha]
  dsimp [q]
  ring

/-- Decay of the complete lower triangular profile, including the three
nonsingular terms in the product expansion. -/
theorem threePointProfileTriangle_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (threePointProfileTriangle α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun ε : ℝ => 1 / |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, one_div, abs_inv, abs_zero] using
      (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).abs
  have hp1 : Tendsto (fun ε : ℝ => (Real.sqrt ε) ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.zero_rpow (by positivity : α + 1 ≠ 0)] using
      he.sqrt.rpow_const (Or.inr (by positivity : 0 ≤ α + 1))
  have hp2 : Tendsto (fun ε : ℝ => (Real.sqrt ε) ^ (α + 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.zero_rpow (by positivity : α + 2 ≠ 0)] using
      he.sqrt.rpow_const (Or.inr (by positivity : 0 ≤ α + 2))
  have hlim : Tendsto (fun ε : ℝ =>
      (Real.sqrt ε) ^ (α + 2) / (α + 2) +
        (2 / |Real.log ε| + 1 / 2) * ((Real.sqrt ε) ^ (α + 1) / (α + 1)) +
        threePointSingularTriangle α ε) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((hp2.div_const (α + 2)).add
      (((hi.const_mul 2).add_const (1 / 2)).mul (hp1.div_const (α + 1)))).add
        (threePointSingularTriangle_tendsto_zero hα)
    simpa only [zero_div, mul_zero, zero_add, add_zero, mul_one_div] using ht
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    have hprof : ∀ t : ℝ, 0 ≤ twoPointProfile ε t := by
      intro t
      unfold twoPointProfile
      have hm : 0 < max t ε := lt_of_lt_of_le hε (le_max_right _ _)
      positivity
    apply intervalIntegral.integral_nonneg (Real.sqrt_nonneg ε)
    intro u hu
    apply mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1 _) (hprof u))
    apply intervalIntegral.integral_nonneg hu.1
    intro v _
    exact hprof v
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact threePointProfileTriangle_le hα hε hε1

/-- The full positive-square profile in (2.13) tends to zero, via the exact
square-to-triangle reduction and the source's logarithmic triangular estimate. -/
theorem threePointProfileEnergy_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (threePointProfileEnergy α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq : threePointProfileEnergy α =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => 2 * threePointProfileTriangle α ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact threePointProfileEnergy_eq_triangle hα hε hε1
  have ht := (threePointProfileTriangle_tendsto_zero hα).const_mul 2
  simpa only [mul_zero] using ht.congr' heq.symm

/-- The signed two-variable scalar profile on the support box in (2.13). -/
def threePointCutoffEnergy (α ε : ℝ) : ℝ :=
  ∫ u in -Real.sqrt ε..Real.sqrt ε, ∫ v in -Real.sqrt ε..Real.sqrt ε,
    twoPointProfile ε |u| * twoPointProfile ε |v| * (max |u| |v|) ^ α

/-- Reflection and then square symmetry give exactly eight lower triangles. -/
theorem threePointCutoffEnergy_eq_triangle {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    threePointCutoffEnergy α ε = 8 * threePointProfileTriangle α ε := by
  have hp := threePointProfile_continuous hε hε1
  have hk : Continuous (fun p : ℝ × ℝ =>
      twoPointProfile ε p.1 * twoPointProfile ε p.2 * (max p.1 p.2) ^ α) :=
    ((hp.comp continuous_fst).mul (hp.comp continuous_snd)).mul
      ((continuous_fst.max continuous_snd).rpow_const (fun _ => Or.inr hα.le))
  rw [threePointCutoffEnergy, integral_abs_square (Real.sqrt_nonneg ε) hk]
  change 4 * threePointProfileEnergy α ε = _
  rw [threePointProfileEnergy_eq_triangle hα hε hε1]
  ring

/-- The complete scalar two-variable bound in (2.13) tends to zero for every
positive correlation exponent. Factorial-measure and spatial-window adapters
are independent of this estimate. -/
theorem threePointCutoffEnergy_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (threePointCutoffEnergy α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq : threePointCutoffEnergy α =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => 8 * threePointProfileTriangle α ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact threePointCutoffEnergy_eq_triangle hα hε hε1
  have ht := (threePointProfileTriangle_tendsto_zero hα).const_mul 8
  simpa only [mul_zero] using ht.congr' heq.symm

end
end CollisionNoncollision
