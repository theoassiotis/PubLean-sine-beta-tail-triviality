module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace SineBetaTailTriviality

/-- Cauchy–Schwarz against the constant function on a positive finite measure. -/
theorem sq_integral_le_measureReal_mul_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    {g : X → ℝ} (hg : Integrable g μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, g x ^ 2 ∂μ := by
  let m := μ.real univ
  let I := ∫ x, g x ∂μ
  let J := ∫ x, g x ^ 2 ∂μ
  let c := I / m
  have hExpand : (fun x => (g x - c) ^ 2) =
      (fun x => (g x ^ 2 - (2 * c) * g x) + c ^ 2) := by
    funext x
    ring
  have hi : Integrable (fun x => g x ^ 2 - (2 * c) * g x) μ :=
    hg₂.sub (hg.const_mul _)
  have hSub : (∫ x, g x ^ 2 - (2 * c) * g x ∂μ) =
      J - (2 * c) * I := by
    have h := integral_sub hg₂ (hg.const_mul (2 * c))
    simpa only [Pi.sub_apply, integral_const_mul, J, I] using h
  have hIntegral : (∫ x, (g x - c) ^ 2 ∂μ) = J - (2 * c) * I + m * c ^ 2 := by
    rw [hExpand, integral_add hi (integrable_const (c ^ 2)), hSub, integral_const, smul_eq_mul]
  have hNonneg : 0 ≤ J - (2 * c) * I + m * c ^ 2 := by
    rw [← hIntegral]
    exact integral_nonneg fun x => sq_nonneg (g x - c)
  have hMul := mul_nonneg hμ.le hNonneg
  have hId : m * (J - (2 * c) * I + m * c ^ 2) = m * J - I ^ 2 := by
    have hm : m ≠ 0 := hμ.ne'
    dsimp only [c]
    field_simp
    ring
  change 0 ≤ m * (J - (2 * c) * I + m * c ^ 2) at hMul
  rw [hId] at hMul
  exact sub_nonneg.mp hMul

private theorem sq_sub_le_length_mul_setIntegral_sq_of_lt {u u' : ℝ → ℝ}
    {a b x y : ℝ} (hu : ∀ z ∈ Icc a b, HasDerivAt u (u' z) z)
    (hu' : ContinuousOn u' (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x < y) :
    (u y - u x) ^ 2 ≤ (b - a) * ∫ z in Icc a b, (u' z) ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Icc x y)
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hCont : ContinuousOn u (Icc x y) := fun z hz =>
    (hu z (hsub hz)).continuousAt.continuousWithinAt
  have hCont' : ContinuousOn u' (Icc x y) := hu'.mono hsub
  have hDerivInt : Integrable u' μ := hCont'.integrableOn_compact isCompact_Icc
  have hDerivSqInt : Integrable (fun z => (u' z) ^ 2) μ :=
    (hCont'.pow 2).integrableOn_compact isCompact_Icc
  have hμ : μ.real univ = y - x := by
    simp [μ, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
  have hFTC : (∫ z, u' z ∂μ) = u y - u x := by
    change (∫ z in Icc x y, u' z) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le hCont
      (fun z hz => hu z (hsub (Ioo_subset_Icc_self hz)))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxy.le enorm_ne_top).2 hDerivInt
  have h₀ := sq_integral_le_measureReal_mul_integral_sq μ (hμ.symm ▸ sub_pos.mpr hxy)
    hDerivInt hDerivSqInt
  rw [hFTC, hμ] at h₀
  have hMono : (∫ z in Icc x y, (u' z) ^ 2) ≤ ∫ z in Icc a b, (u' z) ^ 2 := by
    exact setIntegral_mono_set ((hu'.pow 2).integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun z => sq_nonneg (u' z)) (ae_of_all _ hsub)
  calc
    _ ≤ (y - x) * ∫ z in Icc x y, (u' z) ^ 2 := h₀
    _ ≤ (y - x) * ∫ z in Icc a b, (u' z) ^ 2 :=
      mul_le_mul_of_nonneg_left hMono (sub_nonneg.mpr hxy.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hx.1, hy.2])
      (integral_nonneg fun z => sq_nonneg (u' z))

/-- Pointwise one-coordinate oscillation estimate on a compact interval. -/
theorem sq_sub_le_boxLength_mul_setIntegral_sq_deriv {u u' : ℝ → ℝ}
    {a b x y : ℝ} (hu : ∀ z ∈ Icc a b, HasDerivAt u (u' z) z)
    (hu' : ContinuousOn u' (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (u x - u y) ^ 2 ≤ (b - a) * ∫ z in Icc a b, (u' z) ^ 2 := by
  rcases lt_trichotomy y x with h | rfl | h
  · exact sq_sub_le_length_mul_setIntegral_sq_of_lt hu hu' hy hx h
  · have hlen : 0 ≤ b - a := sub_nonneg.mpr (hy.1.trans hy.2)
    have hnonneg : 0 ≤ ∫ z in Icc a b, (u' z) ^ 2 :=
      integral_nonneg fun z => sq_nonneg (u' z)
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hlen hnonneg
  · rw [show (u x - u y) ^ 2 = (u y - u x) ^ 2 by ring]
    exact sq_sub_le_length_mul_setIntegral_sq_of_lt hu hu' hx hy h

/-- The squared oscillation against two independent samples. -/
noncomputable def pairSquaredOscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ∂(μ.prod μ)

private theorem measurable_pairSquare {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun z : X × X => ENNReal.ofReal ((f z.1 - f z.2) ^ 2)) :=
  (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal

theorem ae_eq_const_of_pairSquaredOscillation_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hZero : pairSquaredOscillation μ f = 0) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c := by
  have hAE : ∀ᵐ z ∂(μ.prod μ), ENNReal.ofReal ((f z.1 - f z.2) ^ 2) = 0 :=
    (lintegral_eq_zero_iff (measurable_pairSquare hf)).1 hZero
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hAE).exists
  refine ⟨f x, ?_⟩
  filter_upwards [hx] with y hy
  have h := ENNReal.ofReal_eq_zero.1 hy
  have hEq : f x - f y = 0 := by
    by_contra hne
    exact (not_lt_of_ge h) (sq_pos_of_ne_zero hne)
  exact (sub_eq_zero.mp hEq).symm

private theorem lintegral_prod_fst_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : X × X, g z.1 ∂(μ.prod μ)) = ∫⁻ x, g x ∂μ := by
  rw [lintegral_prod (fun z : X × X => g z.1) (hg.comp measurable_fst).aemeasurable]
  simp

private theorem lintegral_prod_snd_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : X × X, g z.2 ∂(μ.prod μ)) = ∫⁻ x, g x ∂μ := by
  rw [lintegral_prod_symm' (fun z : X × X => g z.2) (hg.comp measurable_snd)]
  simp

theorem pairSquaredOscillation_le_of_sq_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f u : X → ℝ}
    (hf : Measurable f) (hu : Measurable u) :
    pairSquaredOscillation μ f ≤ 3 * ((∫⁻ x, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) +
      pairSquaredOscillation μ u + ∫⁻ x, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) := by
  let g : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((f x - u x) ^ 2)
  let H : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal ((u z.1 - u z.2) ^ 2)
  have hg : Measurable g := ((hf.sub hu).pow_const 2).ennreal_ofReal
  have hFst : Measurable (fun z : X × X => g z.1) := hg.comp measurable_fst
  have hSnd : Measurable (fun z : X × X => g z.2) := hg.comp measurable_snd
  have hH : Measurable H := measurable_pairSquare hu
  have hFirst : Measurable (fun z : X × X => g z.1 + H z) := hFst.add hH
  have hAll : Measurable (fun z : X × X => g z.1 + H z + g z.2) := hFirst.add hSnd
  have hPoint (z : X × X) :
      ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ≤ 3 * (g z.1 + H z + g z.2) := by
    let a := f z.1 - u z.1
    let b := u z.1 - u z.2
    let c := f z.2 - u z.2
    have hEq : f z.1 - f z.2 = a + b - c := by dsimp [a,b,c]; ring
    have hSq : (f z.1 - f z.2) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      rw [hEq]
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
    have h := ENNReal.ofReal_le_ofReal hSq
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] at h
    exact h
  calc
    _ ≤ ∫⁻ z : X × X, 3 * (g z.1 + H z + g z.2) ∂(μ.prod μ) :=
      lintegral_mono hPoint
    _ = _ := by
      rw [lintegral_const_mul _ hAll, lintegral_add_left hFirst, lintegral_add_left hFst,
        lintegral_prod_fst_probability μ hg,
        lintegral_prod_snd_probability μ hg]
      rfl

/-- A limit in squared error of functions with vanishing two-point
oscillation is almost everywhere constant. -/
theorem ae_eq_const_of_tendsto_pairSquaredOscillation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {u : ℕ → X → ℝ}
    (hf : Measurable f) (hu : ∀ n, Measurable (u n))
    (hL2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((f x - u n x) ^ 2) ∂μ) atTop (𝓝 0))
    (hPair : Tendsto (fun n => pairSquaredOscillation μ (u n)) atTop (𝓝 0)) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c := by
  have hT := ENNReal.Tendsto.const_mul ((hL2.add hPair).add hL2) (a := 3) (Or.inr (by simp))
  simp only [add_zero, mul_zero] at hT
  have hLe : pairSquaredOscillation μ f ≤ 0 :=
    ge_of_tendsto' hT fun n => pairSquaredOscillation_le_of_sq_error μ hf (hu n)
  exact ae_eq_const_of_pairSquaredOscillation_eq_zero hf (nonpos_iff_eq_zero.1 hLe)

/-- The one-coordinate zero-energy consequence on a compact interval. -/
theorem ae_eq_const_of_tendsto_intervalEnergy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {f : ℝ → ℝ} {u u' : ℕ → ℝ → ℝ}
    (hf : Measurable f) (hu : ∀ n, Measurable (u n))
    (hDeriv : ∀ n, ∀ z ∈ Icc a b, HasDerivAt (u n) (u' n z) z)
    (hCont : ∀ n, ContinuousOn (u' n) (Icc a b))
    (hL2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((f x - u n x) ^ 2) ∂μ) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n => ∫ z in Icc a b, (u' n z) ^ 2) atTop (𝓝 0)) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c := by
  apply ae_eq_const_of_tendsto_pairSquaredOscillation hf hu hL2
  have hb (n : ℕ) :
      pairSquaredOscillation μ (u n) ≤ ENNReal.ofReal ((b - a) * ∫ z in Icc a b, (u' n z) ^ 2) := by
    unfold pairSquaredOscillation
    calc
      _ ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal ((b - a) * ∫ z in Icc a b, (u' n z) ^ 2)
          ∂(μ.prod μ) := by
        apply lintegral_mono_ae
        have hμpair : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Icc a b ∧ z.2 ∈ Icc a b :=
          (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
            (hμ.mono fun _ hx => hμ.mono fun _ hy => ⟨hx,hy⟩)
        filter_upwards [hμpair] with z hz
        exact ENNReal.ofReal_le_ofReal
          (sq_sub_le_boxLength_mul_setIntegral_sq_deriv (hDeriv n) (hCont n) hz.1 hz.2)
      _ = _ := by simp
  have hT : Tendsto (fun n => ENNReal.ofReal ((b - a) * ∫ z in Icc a b, (u' n z) ^ 2))
      atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hEnergy.const_mul (b - a))
    change Tendsto (ENNReal.ofReal ∘ fun n => (b - a) * ∫ z in Icc a b, (u' n z) ^ 2)
      atTop (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => bot_le) hb

private theorem lintegral_prod_prod_eq_four {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {H : (X × Y) × (X × Y) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, H z ∂((μ.prod ν).prod (μ.prod ν))) =
      ∫⁻ x, ∫⁻ s, ∫⁻ y, ∫⁻ t, H ((x,s),(y,t)) ∂ν ∂μ ∂ν ∂μ := by
  rw [lintegral_prod H hH.aemeasurable]
  have hm : Measurable (fun p : X × Y => ∫⁻ q, H (p,q) ∂(μ.prod ν)) :=
    hH.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro s
  exact lintegral_prod (fun q => H ((x,s),q))
    (hH.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Shared-coordinate insertion bounds oscillation on a product by the
two conditional squared oscillations. -/
theorem pairSquaredOscillation_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : Measurable f) :
    pairSquaredOscillation (μ.prod ν) f ≤
      2 * ((∫⁻ s, pairSquaredOscillation μ (fun x => f (x,s)) ∂ν) +
        ∫⁻ x, pairSquaredOscillation ν (fun s => f (x,s)) ∂μ) := by
  let W₁ : (X × Y) × (X × Y) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((f z.1 - f (z.2.1,z.1.2)) ^ 2)
  let W₂ : (X × Y) × (X × Y) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((f (z.2.1,z.1.2) - f z.2) ^ 2)
  have hm : Measurable (fun z : (X × Y) × (X × Y) => f (z.2.1,z.1.2)) :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hW₁ : Measurable W₁ := (((hf.comp measurable_fst).sub hm).pow_const 2).ennreal_ofReal
  have hW₂ : Measurable W₂ := ((hm.sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have hPoint (z : (X × Y) × (X × Y)) :
      ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ≤ 2 * (W₁ z + W₂ z) := by
    have hSq : (f z.1 - f z.2) ^ 2 ≤
        2 * ((f z.1 - f (z.2.1,z.1.2)) ^ 2 + (f (z.2.1,z.1.2) - f z.2) ^ 2) := by
      nlinarith only [sq_nonneg ((f z.1 - f (z.2.1,z.1.2)) - (f (z.2.1,z.1.2) - f z.2))]
    have h := ENNReal.ofReal_le_ofReal hSq
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] at h
    exact h
  have hI₁ : (∫⁻ z, W₁ z ∂((μ.prod ν).prod (μ.prod ν))) =
      ∫⁻ s, pairSquaredOscillation μ (fun x => f (x,s)) ∂ν := by
    rw [lintegral_prod_prod_eq_four μ ν hW₁]
    simp only [W₁, lintegral_const, measure_univ, mul_one]
    let G : X × Y → ℝ≥0∞ := fun p => ∫⁻ y, ENNReal.ofReal ((f p - f (y,p.2)) ^ 2) ∂μ
    have hG : Measurable G := by
      have hBody : Measurable (fun p : (X × Y) × X =>
          ENNReal.ofReal ((f p.1 - f (p.2,p.1.2)) ^ 2)) :=
        (((hf.comp measurable_fst).sub (hf.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).pow_const 2).ennreal_ofReal
      exact hBody.lintegral_prod_right' (ν := μ)
    change (∫⁻ x, ∫⁻ s, G (x,s) ∂ν ∂μ) = _
    rw [lintegral_lintegral_swap hG.aemeasurable]
    apply lintegral_congr
    intro s
    symm
    have hfs : Measurable (fun x : X => f (x,s)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    exact lintegral_prod _ (measurable_pairSquare hfs).aemeasurable
  have hI₂ : (∫⁻ z, W₂ z ∂((μ.prod ν).prod (μ.prod ν))) =
      ∫⁻ x, pairSquaredOscillation ν (fun s => f (x,s)) ∂μ := by
    rw [lintegral_prod_prod_eq_four μ ν hW₂]
    simp only [W₂, lintegral_const, measure_univ, mul_one]
    let G : Y × X → ℝ≥0∞ := fun p => ∫⁻ t, ENNReal.ofReal ((f (p.2,p.1) - f (p.2,t)) ^ 2) ∂ν
    have hG : Measurable G := by
      have hBody : Measurable (fun p : (Y × X) × Y =>
          ENNReal.ofReal ((f (p.1.2,p.1.1) - f (p.1.2,p.2)) ^ 2)) :=
        (((hf.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst))).sub
          (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2).ennreal_ofReal
      exact hBody.lintegral_prod_right' (ν := ν)
    change (∫⁻ s, ∫⁻ y, G (s,y) ∂μ ∂ν) = _
    rw [lintegral_lintegral_swap hG.aemeasurable]
    apply lintegral_congr
    intro y
    symm
    have hfy : Measurable (fun s : Y => f (y,s)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ (measurable_pairSquare hfy).aemeasurable
  have hSum : Measurable (fun z => W₁ z + W₂ z) := hW₁.add hW₂
  calc
    _ ≤ ∫⁻ z, 2 * (W₁ z + W₂ z) ∂((μ.prod ν).prod (μ.prod ν)) := lintegral_mono hPoint
    _ = _ := by rw [lintegral_const_mul _ hSum, lintegral_add_left hW₁, hI₁, hI₂]

/-- Uniform measure on a compact interval. The uses below have positive length. -/
noncomputable def closedIntervalUniform (a b : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ) (Icc a b))⁻¹ • (volume : Measure ℝ).restrict (Icc a b)

theorem isProbabilityMeasure_closedIntervalUniform {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (closedIntervalUniform a b) := by
  refine ⟨?_⟩
  rw [closedIntervalUniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Icc, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.2 (sub_pos.mpr hab)).ne'
  · exact ENNReal.ofReal_ne_top

theorem ae_closedIntervalUniform_mem (a b : ℝ) :
    ∀ᵐ x ∂closedIntervalUniform a b, x ∈ Icc a b := by
  rw [ae_iff]
  change closedIntervalUniform a b (Icc a b)ᶜ = 0
  rw [closedIntervalUniform, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]
  simp

theorem pairSquaredOscillation_closedIntervalUniform_le {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Icc a b)) :
    pairSquaredOscillation (closedIntervalUniform a b) u ≤
      ENNReal.ofReal ((b - a) ^ 2) * ∫⁻ x, ENNReal.ofReal (u' x ^ 2) ∂closedIntervalUniform a b := by
  let μ := closedIntervalUniform a b
  let : IsProbabilityMeasure μ := isProbabilityMeasure_closedIntervalUniform hab
  let l := b - a
  have hl : 0 < l := sub_pos.mpr hab
  have hScale :
      ENNReal.ofReal (l ^ 2) * (∫⁻ x, ENNReal.ofReal (u' x ^ 2) ∂μ) =
        ENNReal.ofReal (l * ∫ x in Icc a b, u' x ^ 2) := by
    have hL : ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal l)⁻¹ = ENNReal.ofReal l := by
      rw [pow_two, ENNReal.ofReal_mul hl.le, mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top, mul_one]
    have hInt : IntegrableOn (fun x => u' x ^ 2) (Icc a b) :=
      (hu'.pow 2).integrableOn_compact isCompact_Icc
    have hLin : (∫⁻ x in Icc a b, ENNReal.ofReal (u' x ^ 2)) =
        ENNReal.ofReal (∫ x in Icc a b, u' x ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x => sq_nonneg (u' x))).symm
    change _ * (∫⁻ x, ENNReal.ofReal (u' x ^ 2) ∂closedIntervalUniform a b) = _
    rw [closedIntervalUniform, lintegral_smul_measure, Real.volume_Icc, hLin]
    change _ * ((ENNReal.ofReal l)⁻¹ * _) = _
    rw [← mul_assoc, hL, ENNReal.ofReal_mul hl.le]
  have hAE : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Icc a b ∧ z.2 ∈ Icc a b :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      ((ae_closedIntervalUniform_mem a b).mono fun _ hx =>
        (ae_closedIntervalUniform_mem a b).mono fun _ hy => ⟨hx,hy⟩)
  rw [hScale]
  calc
    _ ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (l * ∫ x in Icc a b, u' x ^ 2) ∂(μ.prod μ) := by
      apply lintegral_mono_ae
      filter_upwards [hAE] with z hz
      exact ENNReal.ofReal_le_ofReal
        (sq_sub_le_boxLength_mul_setIntegral_sq_deriv hu hu' hz.1 hz.2)
    _ = _ := by simp

/-- Independent uniform coordinates on a finite closed box. -/
noncomputable def closedBoxUniform {n : ℕ} (a b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => closedIntervalUniform (a i) (b i)

theorem isProbabilityMeasure_closedBoxUniform {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) : IsProbabilityMeasure (closedBoxUniform a b) := by
  unfold closedBoxUniform
  let (i : Fin n) := isProbabilityMeasure_closedIntervalUniform (hab i)
  infer_instance

theorem ae_closedBoxUniform_mem {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    ∀ᵐ x ∂closedBoxUniform a b, ∀ i, x i ∈ Icc (a i) (b i) := by
  let (i : Fin n) := isProbabilityMeasure_closedIntervalUniform (hab i)
  apply ae_all_iff.2
  intro i
  have hi := measurePreserving_eval (μ := fun j => closedIntervalUniform (a j) (b j)) i
  exact hi.quasiMeasurePreserving.ae (ae_closedIntervalUniform_mem (a i) (b i))

private theorem measurePreserving_cons_closedBoxUniform {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => Fin.cons p.1 p.2)
      ((closedIntervalUniform (a 0) (b 0)).prod
        (closedBoxUniform (a ∘ Fin.succ) (b ∘ Fin.succ)))
      (closedBoxUniform a b) := by
  let (i : Fin (n+1)) := isProbabilityMeasure_closedIntervalUniform (hab i)
  have h := (measurePreserving_piFinSuccAbove
    (fun i : Fin (n+1) => closedIntervalUniform (a i) (b i)) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  simpa [closedBoxUniform, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Function.comp_def] using h

private theorem pairSquaredOscillation_measurePreserving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] {e : X → Y}
    (he : MeasurePreserving e μ ν) {u : Y → ℝ} (hu : Measurable u) :
    pairSquaredOscillation μ (u ∘ e) = pairSquaredOscillation ν u := by
  unfold pairSquaredOscillation
  rw [← he.map_eq, Measure.map_prod_map μ μ he.measurable he.measurable,
    lintegral_map (measurable_pairSquare hu) (he.measurable.prodMap he.measurable)]
  rfl

/-- Coordinatewise classical derivatives on a closed box lying in an open
smooth sector. The extension off the box is immaterial. -/
def CoordinateDerivativesOnBox {n : ℕ} (a b : Fin n → ℝ) (u : (Fin n → ℝ) → ℝ)
    (D : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ i x, (∀ j, x j ∈ Icc (a j) (b j)) →
    (∀ t ∈ Icc (a i) (b i),
      HasDerivAt (fun s => u (Function.update x i s)) (D i (Function.update x i t)) t) ∧
    ContinuousOn (fun t => D i (Function.update x i t)) (Icc (a i) (b i))

/-- Tensorized oscillation inequality on a finite closed box.
The factor `2 ^ n` comes from inserting a shared coordinate at each
product decomposition. Any finite common bound on squared side lengths works. -/
theorem pairSquaredOscillation_closedBoxUniform_le {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {u : (Fin n → ℝ) → ℝ} (hu : Measurable u)
    {D : Fin n → (Fin n → ℝ) → ℝ} (hD : CoordinateDerivativesOnBox a b u D)
    (hDm : ∀ i, Measurable (D i)) {C : ℝ≥0∞}
    (hC : ∀ i, ENNReal.ofReal ((b i - a i) ^ 2) ≤ C) :
    pairSquaredOscillation (closedBoxUniform a b) u ≤
      (2 ^ n * C) * ∫⁻ x, ∑ i, ENNReal.ofReal (D i x ^ 2) ∂closedBoxUniform a b := by
  induction n with
  | zero =>
    have hz (z : (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
        ENNReal.ofReal ((u z.1 - u z.2) ^ 2) = 0 := by
      rw [Subsingleton.elim z.1 z.2]
      simp
    simp only [pairSquaredOscillation, hz, lintegral_zero]
    exact bot_le
  | succ n ih =>
    let μ := closedIntervalUniform (a 0) (b 0)
    let A : Fin n → ℝ := a ∘ Fin.succ
    let B : Fin n → ℝ := b ∘ Fin.succ
    let ν := closedBoxUniform A B
    let : IsProbabilityMeasure μ := isProbabilityMeasure_closedIntervalUniform (hab 0)
    have hAB (j : Fin n) : A j < B j := hab j.succ
    let : IsProbabilityMeasure ν := isProbabilityMeasure_closedBoxUniform hAB
    let e : ℝ × (Fin n → ℝ) → Fin (n+1) → ℝ := fun p => Fin.cons p.1 p.2
    have he : MeasurePreserving e (μ.prod ν) (closedBoxUniform a b) :=
      measurePreserving_cons_closedBoxUniform hab
    let v : ℝ × (Fin n → ℝ) → ℝ := u ∘ e
    have hv : Measurable v := hu.comp he.measurable
    let d₀ : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (D 0 x ^ 2)
    let d₁ : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun x => ∑ j : Fin n, ENNReal.ofReal (D j.succ x ^ 2)
    have hm₀ : Measurable d₀ := ((hDm 0).pow_const 2).ennreal_ofReal
    have hm₁ : Measurable d₁ :=
      Finset.measurable_sum _ fun j _ => ((hDm j.succ).pow_const 2).ennreal_ofReal
    have hCons (t : ℝ) (z : Fin n → ℝ) (ht : t ∈ Icc (a 0) (b 0))
        (hz : ∀ j, z j ∈ Icc (A j) (B j)) (i : Fin (n+1)) :
        Fin.cons (α := fun _ : Fin (n+1) => ℝ) t z i ∈ Icc (a i) (b i) := by
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact hz j
    have hFirst :
        (∫⁻ z, pairSquaredOscillation μ (fun t => v (t,z)) ∂ν) ≤
          C * ∫⁻ x, d₀ x ∂closedBoxUniform a b := by
      have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) => d₀ (e p)) :=
        hm₀.comp he.measurable
      calc
        _ ≤ ∫⁻ z, C * ∫⁻ t, d₀ (e (t,z)) ∂μ ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ae_closedBoxUniform_mem hAB] with z hz
          have h := hD 0 (Fin.cons (a 0) z) (hCons (a 0) z ⟨le_rfl, (hab 0).le⟩ hz)
          have hDiff : ∀ t ∈ Icc (a 0) (b 0),
              HasDerivAt (fun r => v (r,z)) (D 0 (e (t,z))) t := by
            simpa only [v, Function.comp_apply, e, Fin.update_cons_zero] using h.1
          have hCont : ContinuousOn (fun t => D 0 (e (t,z))) (Icc (a 0) (b 0)) := by
            simpa only [e, Fin.update_cons_zero] using h.2
          exact (pairSquaredOscillation_closedIntervalUniform_le (hab 0) hDiff hCont).trans
            (mul_le_mul_left (hC 0) _)
        _ = _ := by
          rw [lintegral_const_mul C (hmeas.lintegral_prod_left' (μ := μ)),
            ← lintegral_prod_symm' _ hmeas, he.lintegral_comp hm₀]
    have hRest :
        (∫⁻ t, pairSquaredOscillation ν (fun z => v (t,z)) ∂μ) ≤
          (2 ^ n * C) * ∫⁻ x, d₁ x ∂closedBoxUniform a b := by
      have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) => d₁ (e p)) :=
        hm₁.comp he.measurable
      calc
        _ ≤ ∫⁻ t, (2 ^ n * C) * ∫⁻ z, d₁ (e (t,z)) ∂ν ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_closedIntervalUniform_mem (a 0) (b 0)] with t ht
          have hvₜ : Measurable (fun z : Fin n → ℝ => v (t,z)) :=
            hv.comp (measurable_const.prodMk measurable_id)
          have hDₜ : CoordinateDerivativesOnBox A B (fun z => v (t,z))
              (fun j z => D j.succ (e (t,z))) := by
            intro j z hz
            have h := hD j.succ (Fin.cons t z) (hCons t z ht hz)
            simpa only [v, Function.comp_apply, e, Fin.cons_update, A, B] using h
          have hDmₜ (j : Fin n) : Measurable (fun z => D j.succ (e (t,z))) :=
            (hDm j.succ).comp (he.measurable.comp (measurable_const.prodMk measurable_id))
          exact ih hAB hvₜ hDₜ hDmₜ fun j => hC j.succ
        _ = _ := by
          rw [lintegral_const_mul _ (hmeas.lintegral_prod_right' (ν := ν)),
            ← lintegral_prod _ hmeas.aemeasurable, he.lintegral_comp hm₁]
    rw [← pairSquaredOscillation_measurePreserving he hu]
    apply (pairSquaredOscillation_prod_le μ ν hv).trans
    have hPow : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hExpand :
        (∫⁻ x, ∑ i, ENNReal.ofReal (D i x ^ 2) ∂closedBoxUniform a b) =
          (∫⁻ x, d₀ x ∂closedBoxUniform a b) + ∫⁻ x, d₁ x ∂closedBoxUniform a b := by
      simp_rw [Fin.sum_univ_succ]
      exact lintegral_add_left hm₀ d₁
    rw [hExpand, pow_succ]
    calc
      _ ≤ 2 * (C * (∫⁻ x, d₀ x ∂closedBoxUniform a b) +
          (2 ^ n * C) * ∫⁻ x, d₁ x ∂closedBoxUniform a b) :=
        mul_le_mul_right (add_le_add hFirst hRest) _
      _ ≤ 2 * ((2 ^ n * C) * (∫⁻ x, d₀ x ∂closedBoxUniform a b) +
          (2 ^ n * C) * ∫⁻ x, d₁ x ∂closedBoxUniform a b) := by
        gcongr
        simpa only [one_mul] using mul_le_mul_left hPow C
      _ = _ := by ring

/-- The product of the normalizing constants of the individual intervals. -/
noncomputable def closedBoxVolumeFactor {n : ℕ} (a b : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, ((volume : Measure ℝ) (Icc (a i) (b i)))⁻¹

theorem closedBoxVolumeFactor_ne_zero {n : ℕ} (a b : Fin n → ℝ) :
    closedBoxVolumeFactor a b ≠ 0 := by
  unfold closedBoxVolumeFactor
  apply Finset.prod_ne_zero_iff.2
  intro i _
  rw [Real.volume_Icc, ENNReal.inv_ne_zero]
  exact ENNReal.ofReal_ne_top

theorem closedBoxVolumeFactor_ne_top {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    closedBoxVolumeFactor a b ≠ ⊤ := by
  unfold closedBoxVolumeFactor
  apply ENNReal.prod_ne_top
  intro i _
  rw [Real.volume_Icc, ENNReal.inv_ne_top]
  exact (ENNReal.ofReal_pos.2 (sub_pos.mpr (hab i))).ne'

theorem closedBoxUniform_eq_smul_restrict_volume {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    closedBoxUniform a b = closedBoxVolumeFactor a b •
      (volume : Measure (Fin n → ℝ)).restrict (univ.pi (fun i => Icc (a i) (b i))) := by
  let (i : Fin n) := isProbabilityMeasure_closedIntervalUniform (hab i)
  unfold closedBoxUniform
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (.univ_pi hs),
    ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [closedBoxVolumeFactor, closedIntervalUniform, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs _), Finset.prod_mul_distrib]

/-- Vanishing energy and squared-error convergence imply constancy on a
finite box with its normalized uniform measure. -/
theorem ae_eq_const_of_tendsto_closedBoxUniformEnergy {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {f : (Fin n → ℝ) → ℝ} {u : ℕ → (Fin n → ℝ) → ℝ}
    {D : ℕ → Fin n → (Fin n → ℝ) → ℝ} (hf : Measurable f) (hu : ∀ k, Measurable (u k))
    (hD : ∀ k, CoordinateDerivativesOnBox a b (u k) (D k))
    (hDm : ∀ k i, Measurable (D k i))
    (hL2 : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((f x - u k x) ^ 2) ∂closedBoxUniform a b)
      atTop (𝓝 0))
    (hEnergy : Tendsto (fun k => ∫⁻ x, ∑ i, ENNReal.ofReal (D k i x ^ 2) ∂closedBoxUniform a b)
      atTop (𝓝 0)) :
    ∃ c : ℝ, f =ᵐ[closedBoxUniform a b] fun _ => c := by
  let : IsProbabilityMeasure (closedBoxUniform a b) := isProbabilityMeasure_closedBoxUniform hab
  apply ae_eq_const_of_tendsto_pairSquaredOscillation hf hu hL2
  let C : ℝ≥0∞ := ENNReal.ofReal (∑ i, (b i - a i) ^ 2)
  have hC (i : Fin n) : ENNReal.ofReal ((b i - a i) ^ 2) ≤ C := by
    apply ENNReal.ofReal_le_ofReal
    exact Finset.single_le_sum (f := fun j : Fin n => (b j - a j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hTop : (2 : ℝ≥0∞) ^ n * C ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top
  have hBound (k : ℕ) := pairSquaredOscillation_closedBoxUniform_le hab (hu k) (hD k) (hDm k) hC
  have hT := ENNReal.Tendsto.const_mul hEnergy (Or.inr hTop)
  simp only [mul_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => bot_le) hBound

/-- The local zero-energy result with the unnormalized restricted Lebesgue
measure used to compare with a positive sector density. -/
theorem ae_eq_const_of_tendsto_closedBoxEnergy {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {f : (Fin n → ℝ) → ℝ} {u : ℕ → (Fin n → ℝ) → ℝ}
    {D : ℕ → Fin n → (Fin n → ℝ) → ℝ} (hf : Measurable f) (hu : ∀ k, Measurable (u k))
    (hD : ∀ k, CoordinateDerivativesOnBox a b (u k) (D k))
    (hDm : ∀ k i, Measurable (D k i))
    (hL2 : Tendsto (fun k => ∫⁻ x in univ.pi (fun i => Icc (a i) (b i)),
      ENNReal.ofReal ((f x - u k x) ^ 2)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun k => ∫⁻ x in univ.pi (fun i => Icc (a i) (b i)),
      ∑ i, ENNReal.ofReal (D k i x ^ 2)) atTop (𝓝 0)) :
    ∃ c : ℝ, f =ᵐ[(volume : Measure (Fin n → ℝ)).restrict
      (univ.pi (fun i => Icc (a i) (b i)))] fun _ => c := by
  have hNorm := closedBoxUniform_eq_smul_restrict_volume hab
  have hCt := closedBoxVolumeFactor_ne_top hab
  have hL2' : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((f x - u k x) ^ 2) ∂closedBoxUniform a b)
      atTop (𝓝 0) := by
    rw [hNorm]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL2 (Or.inr hCt)
  have hEnergy' : Tendsto (fun k => ∫⁻ x, ∑ i, ENNReal.ofReal (D k i x ^ 2) ∂closedBoxUniform a b)
      atTop (𝓝 0) := by
    rw [hNorm]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hEnergy (Or.inr hCt)
  obtain ⟨c, hc⟩ := ae_eq_const_of_tendsto_closedBoxUniformEnergy hab hf hu hD hDm hL2' hEnergy'
  rw [hNorm] at hc
  exact ⟨c, (Measure.ae_ennreal_smul_measure_iff (closedBoxVolumeFactor_ne_zero a b)).mp hc⟩

/-- The coordinate derivative extracted from the total derivative. -/
noncomputable def coordinatePartialDerivative {n : ℕ}
    (u : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

theorem measurable_coordinatePartialDerivative {n : ℕ} (u : (Fin n → ℝ) → ℝ) (i : Fin n) :
    Measurable (coordinatePartialDerivative u i) :=
  measurable_fderiv_apply_const ℝ u _

theorem coordinatePartialDerivative_eq_deriv_update {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : DifferentiableAt ℝ u x) (i : Fin n) :
    coordinatePartialDerivative u i x = deriv (fun t => u (Function.update x i t)) (x i) := by
  have hAt : HasFDerivAt u (fderiv ℝ u x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hx.hasFDerivAt
  exact (hAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv.symm

theorem coordinateDerivativesOnBox_of_contDiffOn_open {n : ℕ} {a b : Fin n → ℝ}
    {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    {u : (Fin n → ℝ) → ℝ} {m : ℕ∞ω} (hu : ContDiffOn ℝ m u s) (hm : 1 ≤ m)
    (hBox : univ.pi (fun i => Icc (a i) (b i)) ⊆ s) :
    CoordinateDerivativesOnBox a b u (coordinatePartialDerivative u) := by
  intro i x hx
  have hInto : MapsTo (Function.update x i) (Icc (a i) (b i)) s := by
    intro t ht
    apply hBox
    intro j _
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hji] using hx j
  constructor
  · intro t ht
    have hAt : DifferentiableAt ℝ u (Function.update x i t) :=
      (hu.differentiableOn (ne_of_gt (zero_lt_one.trans_le hm)) _ (hInto ht)).differentiableAt
        (hs.mem_nhds (hInto ht))
    exact hAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
  · have hCont : ContinuousOn (coordinatePartialDerivative u i) s :=
      (hu.continuousOn_fderiv_of_isOpen hs hm).clm_apply continuous_const.continuousOn
    have hUpd : Continuous (fun t : ℝ => Function.update x i t) :=
      (show Continuous (fun _ : ℝ => x) from continuous_const).update i continuous_id
    exact hCont.comp hUpd.continuousOn hInto

end SineBetaTailTriviality

end
