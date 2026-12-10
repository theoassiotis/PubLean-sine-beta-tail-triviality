module

public import SineBetaDLR.CircularRotation
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open AddCircle Filter Finset MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace SineBetaDLR

noncomputable section

/-- Integer frequencies of absolute value at most the specified bandwidth. -/
def circularFrequencyBand (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) M

theorem mem_circularFrequencyBand {M : ℕ} {n : ℤ} :
    n ∈ circularFrequencyBand M ↔ n.natAbs ≤ M := by
  rw [circularFrequencyBand, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]

theorem card_circularFrequencyBand (M : ℕ) : (circularFrequencyBand M).card = 2 * M + 1 := by
  rw [circularFrequencyBand, Int.card_Icc]
  omega

/-- The exact finite Fourier support of a trigonometric polynomial. -/
def CircularBandlimited (M : ℕ) (f : CircularAngle → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t, f t = ∑ n ∈ circularFrequencyBand M, c n * fourier n t

private theorem regroup_fourier_sum {α : Type*} (s : Finset α) (k : α → ℤ)
    (c : α → ℂ) (M : ℕ) (hk : ∀ a ∈ s, k a ∈ circularFrequencyBand M) :
    CircularBandlimited M (fun t => ∑ a ∈ s, c a * fourier (k a) t) := by
  refine ⟨fun n => ∑ a ∈ s.filter (fun a => k a = n), c a, fun t => ?_⟩
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to hk (fun a => c a * fourier (k a) t)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/-- The finite Fourier expansion has exactly the integrated Fourier coefficients. -/
theorem CircularBandlimited.expansion {M : ℕ} {f : CircularAngle → ℂ}
    (hf : CircularBandlimited M f) (t : CircularAngle) :
    f t = ∑ n ∈ circularFrequencyBand M, fourierCoeff f n * fourier n t := by
  obtain ⟨c, hc⟩ := hf
  have hEq : f = ∑ n ∈ circularFrequencyBand M, fun t => c n * fourier n t := by
    funext t
    simpa only [Finset.sum_apply] using hc t
  have hcoeff (n : ℤ) (hn : n ∈ circularFrequencyBand M) : fourierCoeff f n = c n := by
    rw [hEq, fourierCoeff.sum _ _ (fun i _ =>
      ((fourier i).continuous.const_mul (c i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier]
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
  rw [hc]
  exact Finset.sum_congr rfl (fun n hn => by rw [hcoeff n hn])

theorem CircularBandlimited.mul {M L : ℕ} {f g : CircularAngle → ℂ}
    (hf : CircularBandlimited M f) (hg : CircularBandlimited L g) :
    CircularBandlimited (M + L) (fun t => f t * g t) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  have hprod : (fun t => f t * g t) = fun t =>
      ∑ p ∈ circularFrequencyBand M ×ˢ circularFrequencyBand L,
        (c p.1 * d p.2) * fourier (p.1 + p.2) t := by
    funext t
    rw [hc, hd, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fourier_add]
    ring
  rw [hprod]
  apply regroup_fourier_sum
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  rw [mem_circularFrequencyBand] at hp₁ hp₂ ⊢
  exact (Int.natAbs_add_le p.1 p.2).trans (Nat.add_le_add hp₁ hp₂)

theorem CircularBandlimited.const_mul {M : ℕ} {f : CircularAngle → ℂ}
    (hf : CircularBandlimited M f) (c : ℂ) :
    CircularBandlimited M (fun t => c * f t) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun n => c * a n, fun t => ?_⟩
  dsimp only
  rw [ha, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => (mul_assoc _ _ _).symm)

theorem circularAngleHaar_eq_haarAddCircle :
    circularAngleHaar = (AddCircle.haarAddCircle : Measure CircularAngle) := by
  rw [circularAngleHaar, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]

theorem integral_circularAngleHaar_eq_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : CircularAngle → E) (a : ℝ) :
    (∫ t, f t ∂circularAngleHaar) =
      (2 * Real.pi)⁻¹ • ∫ t in a..a + 2 * Real.pi, f (t : CircularAngle) := by
  rw [circularAngleHaar_eq_haarAddCircle, AddCircle.integral_haarAddCircle,
    AddCircle.intervalIntegral_preimage]

/-- The one-sided Dirichlet sum of M consecutive Fourier modes. -/
def circularDirichletSum (M : ℕ) (t : CircularAngle) : ℂ :=
  ∑ j ∈ Finset.range M, fourier (j : ℤ) t

theorem continuous_circularDirichletSum (M : ℕ) : Continuous (circularDirichletSum M) :=
  continuous_finsetSum _ (fun _ _ => (fourier _).continuous)

theorem circularDirichletSum_bandlimited (M : ℕ) :
    CircularBandlimited M (circularDirichletSum M) := by
  have h : circularDirichletSum M = fun t =>
      ∑ j ∈ Finset.range M, (1 : ℂ) * fourier (j : ℤ) t := by
    funext t
    simp [circularDirichletSum]
  rw [h]
  apply regroup_fourier_sum
  intro j hj
  exact mem_circularFrequencyBand.mpr (Finset.mem_range.mp hj).le

theorem norm_circularDirichletSum_le (M : ℕ) (t : CircularAngle) :
    ‖circularDirichletSum M t‖ ≤ (M : ℝ) := by
  unfold circularDirichletSum
  exact (norm_sum_le _ _).trans_eq (by simp only [fourier_apply, Circle.norm_coe, sum_const,
    card_range, nsmul_eq_mul, mul_one])

private theorem fourier_radians_coe (n : ℤ) (x : ℝ) :
    fourier n (x : CircularAngle) = Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem half_mul_le_norm_circularDirichletSum {M : ℕ} (hM : 0 < M) {x : ℝ}
    (hx : |x| ≤ (M : ℝ)⁻¹) :
    (M : ℝ) / 2 ≤ ‖circularDirichletSum M (x : CircularAngle)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold circularDirichletSum
  rw [Complex.re_sum]
  calc
    _ = ∑ _j ∈ Finset.range M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjM : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hxb : |(j : ℝ) * x| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ (M : ℝ) * (M : ℝ)⁻¹ := mul_le_mul hjM hx (abs_nonneg _) (Nat.cast_nonneg _)
          _ = _ := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
      rw [fourier_radians_coe]
      have he : Complex.I * ((j : ℤ) : ℂ) * (x : ℂ) = (((j : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [he, Complex.exp_ofReal_mul_I_re]
      have hs : ((j : ℝ) * x) ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hxb)
      linarith [Real.one_sub_sq_div_two_le_cos (x := (j : ℝ) * x)]

private theorem norm_circularDirichletSum_geom {M : ℕ} {x : ℝ}
    (hx : 0 < x) (hxπ : x ≤ Real.pi) :
    ‖circularDirichletSum M (x : CircularAngle)‖ ≤ Real.pi / x := by
  let z := Complex.exp (Complex.I * (x : ℂ))
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hGeom : circularDirichletSum M (x : CircularAngle) * (z - 1) = z ^ M - 1 := by
    have hPow (j : ℕ) : fourier (j : ℤ) (x : CircularAngle) = z ^ j := by
      rw [fourier_radians_coe, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [circularDirichletSum, hPow, geom_sum_mul]
  have hchord : 2 / Real.pi * x ≤ ‖z - 1‖ := by
    change _ ≤ ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_nonneg]
    · have hs := Real.mul_le_sin (x := x / 2) (by positivity) (by linarith)
      linarith
    · positivity [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x / 2 by positivity)
        (by linarith : x / 2 ≤ Real.pi)]
  have hproduct : ‖circularDirichletSum M (x : CircularAngle)‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hGeom]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow, hz])
  apply (le_div_iff₀ hx).mpr
  have hbound := (mul_le_mul_of_nonneg_left hchord (norm_nonneg
    (circularDirichletSum M (x : CircularAngle)))).trans hproduct
  have hb : ‖circularDirichletSum M (x : CircularAngle)‖ * (2 / Real.pi * x) =
      2 / Real.pi * (‖circularDirichletSum M (x : CircularAngle)‖ * x) := by ring
  rw [hb, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hbound
  linarith

private theorem circularDirichletSum_sq_expansion (M : ℕ) (t : CircularAngle) :
    ((‖circularDirichletSum M t‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, fourier ((p.2 : ℤ) - p.1) t := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, circularDirichletSum,
    star_sum, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_eq_neg_add, fourier_add, fourier_neg, Complex.star_def]

/-- The square of the Dirichlet sum has a bandwidth of at most M. -/
theorem circularDirichletSum_sq_bandlimited (M : ℕ) :
    CircularBandlimited M (fun t => ((‖circularDirichletSum M t‖ ^ 2 : ℝ) : ℂ)) := by
  have hf : (fun t => ((‖circularDirichletSum M t‖ ^ 2 : ℝ) : ℂ)) =
      fun t => ∑ p ∈ Finset.range M ×ˢ Finset.range M, (1 : ℂ) * fourier ((p.2 : ℤ) - p.1) t := by
    funext t
    simp only [one_mul, circularDirichletSum_sq_expansion]
  rw [hf]
  apply regroup_fourier_sum
  intro p hp
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
  simp only [Finset.mem_range] at hi hj
  rw [circularFrequencyBand, Finset.mem_Icc]
  constructor <;> omega

private theorem integral_fourier_circularAngleHaar (m : ℤ) :
    (∫ t, fourier m t ∂circularAngleHaar) = if m = 0 then 1 else 0 := by
  have h : (∫ t, fourier m t ∂circularAngleHaar) =
      fourierCoeff (fourier (T := 2 * Real.pi) m) 0 := by
    rw [circularAngleHaar_eq_haarAddCircle, fourierCoeff]
    simp
  rw [h, fourierCoeff_fourier]
  split_ifs with hm
  · simp [hm]
  · simp [Pi.single_eq_of_ne, Ne.symm hm]

theorem integral_circularDirichletSum_sq (M : ℕ) :
    (∫ t, ‖circularDirichletSum M t‖ ^ 2 ∂circularAngleHaar) = M := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [circularDirichletSum_sq_expansion]
  rw [integral_finsetSum _ (fun p _ => ((fourier (T := 2 * Real.pi) ((p.2 : ℤ) - p.1)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_fourier_circularAngleHaar]
  rw [Finset.sum_product]
  simp only [sub_eq_zero, Int.ofNat_inj]
  calc
    _ = ∑ i ∈ Finset.range M, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    _ = _ := by simp

private theorem norm_integral_fourierCoeff_of_nonneg {f : CircularAngle → ℝ}
    (hf : ∀ t, 0 ≤ f t) (m : ℤ) :
    ‖fourierCoeff (fun t => (f t : ℂ)) m‖ ≤ ∫ t, f t ∂circularAngleHaar := by
  rw [fourierCoeff, ← circularAngleHaar_eq_haarAddCircle]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (hf t), one_mul]

theorem norm_fourierCoeff_circularDirichletSum_sq_le (M : ℕ) (m : ℤ) :
    ‖fourierCoeff (fun t => ((‖circularDirichletSum M t‖ ^ 2 : ℝ) : ℂ)) m‖ ≤ M :=
  (norm_integral_fourierCoeff_of_nonneg (fun _ => sq_nonneg _) m).trans_eq
    (integral_circularDirichletSum_sq M)

/-- Haar normalization of the positive Jackson kernel. -/
def circularJacksonNormalizer (M : ℕ) : ℝ :=
  ∫ t, ‖circularDirichletSum M t‖ ^ 4 ∂circularAngleHaar

private theorem circularJacksonNormalizer_interval (M : ℕ) :
    circularJacksonNormalizer M = (2 * Real.pi)⁻¹ *
      ∫ t in -Real.pi..Real.pi, ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4 := by
  rw [circularJacksonNormalizer, integral_circularAngleHaar_eq_interval _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul]

theorem circularJacksonNormalizer_lower {M : ℕ} (hM : 0 < M) :
    (M : ℝ) ^ 3 / (16 * (2 * Real.pi)) ≤ circularJacksonNormalizer M := by
  let a : ℝ := (M : ℝ)⁻¹
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have ha : 0 < a := by positivity
  have haπ : a ≤ Real.pi := by
    exact ((inv_le_one₀ (by positivity)).mpr hM').trans (by linarith [Real.two_le_pi])
  let f (t : ℝ) := ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4
  have hfc : Continuous f := ((continuous_circularDirichletSum M).comp
    (AddCircle.continuous_mk' (2 * Real.pi))).norm.pow 4
  have hLow : (∫ t in 0..a, ((M : ℝ) / 2) ^ 4) ≤ ∫ t in 0..a, f t := by
    apply intervalIntegral.integral_mono_on ha.le (continuous_const.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)
    intro t ht
    have ht' : |t| ≤ a := by simpa [abs_of_nonneg ht.1] using ht.2
    exact pow_le_pow_left₀ (by positivity) (half_mul_le_norm_circularDirichletSum hM ht') 4
  have hHigh : (∫ t in 0..a, f t) ≤ ∫ t in -Real.pi..Real.pi, f t :=
    intervalIntegral.integral_mono_interval (neg_nonpos.mpr Real.pi_pos.le) ha.le haπ
      (Eventually.of_forall (fun _ => by dsimp only [f]; positivity)) (hfc.intervalIntegrable _ _)
  rw [circularJacksonNormalizer_interval]
  change _ ≤ (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, f t
  calc
    _ = (2 * Real.pi)⁻¹ * (∫ t in 0..a, ((M : ℝ) / 2) ^ 4) := by
      rw [intervalIntegral.integral_const, sub_zero]
      change _ = (2 * Real.pi)⁻¹ * (a * ((M : ℝ) / 2) ^ 4)
      dsimp only [a]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hLow.trans hHigh) (by positivity)

theorem circularJacksonNormalizer_pos {M : ℕ} (hM : 0 < M) :
    0 < circularJacksonNormalizer M :=
  lt_of_lt_of_le (by positivity) (circularJacksonNormalizer_lower hM)

/-- The positive fourth-power Dirichlet kernel, normalized to have integral one. -/
def circularJacksonKernel (M : ℕ) (t : CircularAngle) : ℝ :=
  ‖circularDirichletSum M t‖ ^ 4 / circularJacksonNormalizer M

theorem circularJacksonKernel_nonneg (M : ℕ) (t : CircularAngle) :
    0 ≤ circularJacksonKernel M t :=
  div_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))

theorem continuous_circularJacksonKernel (M : ℕ) : Continuous (circularJacksonKernel M) :=
  ((continuous_circularDirichletSum M).norm.pow 4).div_const _

theorem integral_circularJacksonKernel {M : ℕ} (hM : 0 < M) :
    (∫ t, circularJacksonKernel M t ∂circularAngleHaar) = 1 := by
  simp_rw [circularJacksonKernel, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ (circularJacksonNormalizer_pos hM).ne'

theorem circularJacksonKernel_bandlimited (M : ℕ) :
    CircularBandlimited (2 * M) (fun t => (circularJacksonKernel M t : ℂ)) := by
  have h := ((circularDirichletSum_sq_bandlimited M).mul
    (circularDirichletSum_sq_bandlimited M)).const_mul
      ((circularJacksonNormalizer M : ℂ)⁻¹)
  convert h using 1
  · omega
  · funext t
    rw [circularJacksonKernel, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_pow,
      Complex.ofReal_pow, ← pow_add]
    ring

theorem norm_fourierCoeff_circularJacksonKernel_le {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ‖fourierCoeff (fun t => (circularJacksonKernel M t : ℂ)) m‖ ≤ 1 :=
  (norm_integral_fourierCoeff_of_nonneg (circularJacksonKernel_nonneg M) m).trans_eq
    (integral_circularJacksonKernel hM)

/-- The same probability kernel, represented by a real shift in [-π, π]. -/
def circularJacksonLaw (M : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (-Real.pi) Real.pi)).withDensity (fun t =>
    ENNReal.ofReal (circularJacksonKernel M (t : CircularAngle) / (2 * Real.pi)))

theorem integral_circularJacksonLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ℕ) (f : ℝ → E) :
    (∫ t, f t ∂circularJacksonLaw M) =
      (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, circularJacksonKernel M (t : CircularAngle) • f t := by
  have hM : Measurable (fun t : ℝ =>
      ENNReal.ofReal (circularJacksonKernel M (t : CircularAngle) / (2 * Real.pi))) :=
    (((continuous_circularJacksonKernel M).comp (AddCircle.continuous_mk' _)).div_const _).measurable.ennreal_ofReal
  rw [circularJacksonLaw, integral_withDensity_eq_integral_toReal_smul hM
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), ← integral_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (circularJacksonKernel_nonneg M _) (by positivity)),
      ← smul_assoc, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integral_circularJacksonLaw_comp_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ℕ) (f : CircularAngle → E) :
    (∫ t, f (t : CircularAngle) ∂circularJacksonLaw M) =
      ∫ t, circularJacksonKernel M t • f t ∂circularAngleHaar := by
  rw [integral_circularJacksonLaw, integral_circularAngleHaar_eq_interval _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]

theorem circularJacksonLaw_probability {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (circularJacksonLaw M) := by
  constructor
  rw [circularJacksonLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hCont : Continuous (fun t : ℝ =>
      circularJacksonKernel M (t : CircularAngle) / (2 * Real.pi)) :=
    ((continuous_circularJacksonKernel M).comp (AddCircle.continuous_mk' _)).div_const _
  have hInt := hCont.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -Real.pi) (b := Real.pi))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun _ => div_nonneg (circularJacksonKernel_nonneg M _) (by positivity)),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    intervalIntegral.integral_div]
  have h := integral_circularJacksonKernel hM
  rw [integral_circularAngleHaar_eq_interval _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul] at h
  rw [div_eq_mul_inv, mul_comm, h, ENNReal.ofReal_one]

theorem ae_circularJacksonLaw_mem (M : ℕ) :
    ∀ᵐ t ∂circularJacksonLaw M, t ∈ Icc (-Real.pi) Real.pi :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

private theorem fourier_neg_angle (n : ℤ) (t : CircularAngle) :
    fourier n (-t) = star (fourier n t) := by
  simpa only [fourier_apply, zsmul_neg, neg_zsmul, Complex.star_def] using
    (fourier_neg (T := 2 * Real.pi) (n := n) (x := t))

private theorem norm_circularDirichletSum_neg (M : ℕ) (t : CircularAngle) :
    ‖circularDirichletSum M (-t)‖ = ‖circularDirichletSum M t‖ := by
  unfold circularDirichletSum
  simp only [fourier_neg_angle, ← star_sum, norm_star]

private theorem intervalIntegrable_circularJacksonLaw_identity (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ 2 * ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4)
      volume a b :=
  ((continuous_id.pow 2).mul (((continuous_circularDirichletSum M).comp
    (AddCircle.continuous_mk' _)).norm.pow 4)).intervalIntegrable _ _

private theorem integral_inv_sq_le {a : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi) :
    (∫ x in a..Real.pi, (x ^ 2)⁻¹) ≤ a⁻¹ := by
  have h0 : (0 : ℝ) ∉ uIcc a Real.pi := by
    rw [uIcc_of_le haπ]
    exact fun h => ha.not_ge h.1
  have hi := integral_zpow (a := a) (b := Real.pi) (n := -2)
    (Or.inr ⟨by decide, h0⟩)
  norm_num [zpow_neg, zpow_one, zpow_natCast] at hi
  rw [hi]
  have hπ : 0 ≤ Real.pi⁻¹ := by positivity
  linarith

private theorem circularJacksonUnnormalized_secondMoment_le {M : ℕ} (hM : 0 < M) :
    (∫ t in -Real.pi..Real.pi, t ^ 2 * ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4) ≤
      2 * (1 + Real.pi ^ 4) * (M : ℝ) := by
  let a : ℝ := (M : ℝ)⁻¹
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have ha : 0 < a := by positivity
  have haπ : a ≤ Real.pi :=
    ((inv_le_one₀ (by positivity)).mpr hM').trans (by linarith [Real.two_le_pi])
  let f (t : ℝ) := t ^ 2 * ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4
  have hInt (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_circularJacksonLaw_identity M a b
  have hEven (t : ℝ) : f (-t) = f t := by
    simp only [f, neg_sq, AddCircle.coe_neg, norm_circularDirichletSum_neg]
  have hHalf (b : ℝ) :
      (∫ t in -b..b, f t) = 2 * ∫ t in 0..b, f t := by
    have hh := (intervalIntegral.integral_comp_neg (a := 0) (b := b) f)
    simp only [hEven, neg_zero] at hh
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-b) 0) (hInt 0 b),
      ← hh]
    ring
  have hSmall : (∫ t in 0..a, f t) ≤ M := by
    have hsmall := intervalIntegral.integral_mono_on ha.le (hInt 0 a)
      (continuous_const.intervalIntegrable 0 a) (g := fun _ => (M : ℝ) ^ 2)
    calc
      _ ≤ ∫ t in 0..a, (M : ℝ) ^ 2 := by
        apply hsmall
        intro t ht
        have hs : t ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
        have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_circularDirichletSum_le M (t : CircularAngle)) 4
        calc
          f t ≤ a ^ 2 * (M : ℝ) ^ 4 := mul_le_mul hs hd (by positivity) (by positivity)
          _ = _ := by dsimp only [a]; field_simp
      _ = _ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [a]
        field_simp
  have hLarge : (∫ t in a..Real.pi, f t) ≤ Real.pi ^ 4 * (M : ℝ) := by
    have hContinuousInv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc a Real.pi) :=
      ((continuous_id.pow 2).continuousOn).inv₀ (fun t ht => by
        rw [uIcc_of_le haπ] at ht
        exact pow_ne_zero 2 (ha.trans_le ht.1).ne')
    calc
      _ ≤ ∫ t in a..Real.pi, Real.pi ^ 4 * (t ^ 2)⁻¹ := by
        apply intervalIntegral.integral_mono_on haπ (hInt a Real.pi)
          ((continuousOn_const.mul hContinuousInv).intervalIntegrable)
        intro t ht
        have ht₀ := ha.trans_le ht.1
        have hPow := pow_le_pow_left₀ (norm_nonneg _)
          (norm_circularDirichletSum_geom (M := M) ht₀ ht.2) 4
        calc
          f t ≤ t ^ 2 * (Real.pi / t) ^ 4 := mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
          _ = _ := by dsimp only [Pi.mul_apply]; field_simp
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [a] using integral_inv_sq_le ha haπ
  change (∫ t in -Real.pi..Real.pi, f t) ≤ _
  rw [hHalf Real.pi, ← intervalIntegral.integral_add_adjacent_intervals (hInt 0 a) (hInt a Real.pi)]
  linarith

/-- The real shift has second moment bounded by a universal constant times M⁻². -/
theorem integral_sq_circularJacksonLaw_le {M : ℕ} (hM : 0 < M) :
    (∫ t, t ^ 2 ∂circularJacksonLaw M) ≤ 32 * (1 + Real.pi ^ 4) / (M : ℝ) ^ 2 := by
  rw [integral_circularJacksonLaw, smul_eq_mul]
  simp_rw [circularJacksonKernel, smul_eq_mul, div_mul_eq_mul_div, intervalIntegral.integral_div]
  have h : (∫ t in -Real.pi..Real.pi, ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4 * t ^ 2) =
      ∫ t in -Real.pi..Real.pi, t ^ 2 * ‖circularDirichletSum M (t : CircularAngle)‖ ^ 4 := by
    simp_rw [mul_comm]
  rw [h]
  have hDen := circularJacksonNormalizer_lower hM
  have hDen' : 0 < (M : ℝ) ^ 3 / (16 * (2 * Real.pi)) := by positivity
  calc
    _ ≤ (2 * Real.pi)⁻¹ *
        (2 * (1 + Real.pi ^ 4) * (M : ℝ) / circularJacksonNormalizer M) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (circularJacksonUnnormalized_secondMoment_le hM)
        (circularJacksonNormalizer_pos hM).le) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ *
        (2 * (1 + Real.pi ^ 4) * (M : ℝ) / ((M : ℝ) ^ 3 / (16 * (2 * Real.pi)))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hDen' hDen) (by positivity)
    _ = _ := by field_simp; norm_num

end

end SineBetaDLR

end
