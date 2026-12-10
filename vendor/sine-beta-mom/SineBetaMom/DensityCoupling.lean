module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

noncomputable def commonDensityMeasure (p q : ℝ → ℝ≥0∞) : Measure ℝ :=
  volume.withDensity (fun x => min (p x) (q x))

noncomputable def remainingDensityMeasure (p q : ℝ → ℝ≥0∞) : Measure ℝ :=
  volume.withDensity (fun x => p x - min (p x) (q x))

noncomputable def remainingDensityCoupling (p q : ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  ((remainingDensityMeasure p q) univ)⁻¹ •
    (remainingDensityMeasure p q).prod (remainingDensityMeasure q p)

/-- Put the overlapping density on the diagonal and couple the two remaining
parts independently with their common mass. -/
noncomputable def densityCoupling (p q : ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  (commonDensityMeasure p q).map (fun x => (x, x)) + remainingDensityCoupling p q

private theorem commonDensityMeasure_comm (p q : ℝ → ℝ≥0∞) :
    commonDensityMeasure p q = commonDensityMeasure q p := by
  simp only [commonDensityMeasure, min_comm]

private theorem commonDensityMeasure_add_remaining {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) :
    commonDensityMeasure p q + remainingDensityMeasure p q = volume.withDensity p := by
  rw [commonDensityMeasure, remainingDensityMeasure, ← withDensity_add_left (hp.min hq)]
  congr 1
  funext x
  exact add_tsub_cancel_of_le (min_le_left (p x) (q x))

private theorem remainingDensityMeasure_le (p q : ℝ → ℝ≥0∞) :
    remainingDensityMeasure p q ≤ volume.withDensity p :=
  withDensity_mono (Eventually.of_forall fun _ => tsub_le_self)

private theorem remainingDensityMeasure_univ_eq {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    remainingDensityMeasure p q univ = remainingDensityMeasure q p univ := by
  have hP := congrArg (fun m : Measure ℝ => m univ) (commonDensityMeasure_add_remaining hp hq)
  have hQ := congrArg (fun m : Measure ℝ => m univ) (commonDensityMeasure_add_remaining hq hp)
  simp only [Measure.add_apply, measure_univ] at hP hQ
  rw [← commonDensityMeasure_comm p q] at hQ
  have hFinite : commonDensityMeasure p q univ ≠ ∞ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hP ▸ le_add_right le_rfl)
  exact (ENNReal.add_right_inj hFinite).mp (hP.trans hQ.symm)

private theorem remainingDensityMeasure_finite (p q : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (volume.withDensity p)] : IsFiniteMeasure (remainingDensityMeasure p q) :=
  ⟨((Measure.le_iff.mp (remainingDensityMeasure_le p q)) univ MeasurableSet.univ).trans_lt
    (measure_lt_top _ _)⟩

private theorem map_fst_remainingDensityCoupling {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    (remainingDensityCoupling p q).map Prod.fst = remainingDensityMeasure p q := by
  let := remainingDensityMeasure_finite p q
  let := remainingDensityMeasure_finite q p
  rw [remainingDensityCoupling, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
    ← remainingDensityMeasure_univ_eq hp hq, smul_smul]
  by_cases h : remainingDensityMeasure p q univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _), one_smul]

private theorem map_snd_remainingDensityCoupling {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    (remainingDensityCoupling p q).map Prod.snd = remainingDensityMeasure q p := by
  let := remainingDensityMeasure_finite p q
  let := remainingDensityMeasure_finite q p
  rw [remainingDensityCoupling, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul,
    remainingDensityMeasure_univ_eq hp hq]
  by_cases h : remainingDensityMeasure q p univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _), one_smul]

theorem map_fst_densityCoupling {p q : ℝ → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    (densityCoupling p q).map Prod.fst = volume.withDensity p := by
  rw [densityCoupling, Measure.map_add _ _ measurable_fst,
    map_fst_remainingDensityCoupling hp hq, Measure.map_map measurable_fst (by fun_prop)]
  change (commonDensityMeasure p q).map id + remainingDensityMeasure p q = _
  rw [Measure.map_id, commonDensityMeasure_add_remaining hp hq]

theorem map_snd_densityCoupling {p q : ℝ → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    (densityCoupling p q).map Prod.snd = volume.withDensity q := by
  rw [densityCoupling, Measure.map_add _ _ measurable_snd,
    map_snd_remainingDensityCoupling hp hq, Measure.map_map measurable_snd (by fun_prop)]
  change (commonDensityMeasure p q).map id + remainingDensityMeasure q p = _
  rw [Measure.map_id, commonDensityMeasure_comm p q, commonDensityMeasure_add_remaining hq hp]

theorem densityCoupling_isProbabilityMeasure {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    IsProbabilityMeasure (densityCoupling p q) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [map_fst_densityCoupling hp hq]
  infer_instance

private theorem lintegral_densityCoupling_sq_sub_le {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    (∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂densityCoupling p q) ≤
      2 * ((∫⁻ x, ENNReal.ofReal (x ^ 2) ∂remainingDensityMeasure p q) +
        ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂remainingDensityMeasure q p) := by
  have hMeas : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 - z.2) ^ 2)) := by fun_prop
  have hSq : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
  rw [densityCoupling, lintegral_add_measure, lintegral_map hMeas (by fun_prop)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, lintegral_zero, zero_add]
  calc
    _ ≤ ∫⁻ z : ℝ × ℝ, 2 * (ENNReal.ofReal (z.1 ^ 2) + ENNReal.ofReal (z.2 ^ 2))
        ∂remainingDensityCoupling p q := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ((z.1 - z.2) ^ 2) ≤
        2 * (ENNReal.ofReal (z.1 ^ 2) + ENNReal.ofReal (z.2 ^ 2))
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (z.1 + z.2)])
    _ = _ := by
      have hFirst := lintegral_map (μ := remainingDensityCoupling p q) hSq
        (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
      have hSecond := lintegral_map (μ := remainingDensityCoupling p q) hSq
        (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
      rw [map_fst_remainingDensityCoupling hp hq] at hFirst
      rw [map_snd_remainingDensityCoupling hp hq] at hSecond
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      change (∫⁻ z, ((fun x : ℝ => ENNReal.ofReal (x ^ 2)) ∘ Prod.fst) z +
          ((fun x : ℝ => ENNReal.ofReal (x ^ 2)) ∘ Prod.snd) z ∂remainingDensityCoupling p q) = _
      rw [lintegral_add_left (hSq.comp measurable_fst), hFirst, hSecond]
      rfl

private theorem lintegral_remainingDensityMeasure {p q : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (f : ℝ → ℝ≥0∞)
    (h : (∫⁻ x, f x ∂commonDensityMeasure p q) ≠ ∞) :
    (∫⁻ x, f x ∂remainingDensityMeasure p q) =
      (∫⁻ x, f x ∂volume.withDensity p) - (∫⁻ x, f x ∂commonDensityMeasure p q) := by
  rw [← commonDensityMeasure_add_remaining hp hq, lintegral_add_measure,
    ENNReal.add_sub_cancel_left h]

/-- Pointwise density convergence and convergence of the second moments give
law-preserving couplings whose mean square distance tends to zero. -/
theorem tendsto_lintegral_sq_sub_densityCoupling {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {p : ι → ℝ → ℝ≥0∞} {q : ℝ → ℝ≥0∞}
    (hp : ∀ᶠ i in l, Measurable (p i)) (hq : Measurable q)
    (hProb : ∀ᶠ i in l, IsProbabilityMeasure (volume.withDensity (p i)))
    [IsProbabilityMeasure (volume.withDensity q)]
    (hLimit : ∀ᵐ x ∂volume, Tendsto (fun i => p i x) l (𝓝 (q x)))
    (hFinite : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂volume.withDensity q) ≠ ∞)
    (hSecond : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂volume.withDensity (p i)) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂volume.withDensity q))) :
    Tendsto (fun i => ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂densityCoupling (p i) q) l (𝓝 0) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  let M := ∫⁻ x, f x ∂volume.withDensity q
  have hMajor : (∫⁻ x, q x * f x) ≠ ∞ := by
    exact (lintegral_withDensity_eq_lintegral_mul volume hq hf) ▸ hFinite
  have hCommonDensity : Tendsto (fun i => ∫⁻ x, min (p i x) (q x) * f x) l
      (𝓝 (∫⁻ x, q x * f x)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun x => q x * f x) ?_ ?_ hMajor ?_
    · exact hp.mono fun i hi => (hi.min hq).mul hf
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by gcongr; exact min_le_right _ _
    · filter_upwards [hLimit] with x hx
      have hConst : Tendsto (fun _ : ι => q x) l (𝓝 (q x)) := tendsto_const_nhds
      simpa using ENNReal.Tendsto.mul_const (hx.min hConst)
        (Or.inr (show f x ≠ ∞ from ENNReal.ofReal_ne_top))
  have hCommon : Tendsto (fun i => ∫⁻ x, f x ∂commonDensityMeasure (p i) q) l (𝓝 M) := by
    rw [show M = ∫⁻ x, q x * f x from lintegral_withDensity_eq_lintegral_mul volume hq hf]
    apply hCommonDensity.congr'
    filter_upwards [hp] with i hi
    exact (lintegral_withDensity_eq_lintegral_mul volume (hi.min hq) hf).symm
  have hCommonFinite (i : ι) : (∫⁻ x, f x ∂commonDensityMeasure (p i) q) ≠ ∞ := by
    have hle : commonDensityMeasure (p i) q ≤ volume.withDensity q :=
      withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
    exact ne_top_of_le_ne_top hFinite (lintegral_mono' hle le_rfl)
  have hDifference₁ : Tendsto (fun i => ∫⁻ x, f x ∂remainingDensityMeasure (p i) q) l (𝓝 0) := by
    have ht : Tendsto (fun i => (∫⁻ x, f x ∂volume.withDensity (p i)) -
        (∫⁻ x, f x ∂commonDensityMeasure (p i) q)) l (𝓝 (M - M)) :=
      (ENNReal.tendsto_sub (Or.inl hFinite)).comp (hSecond.prodMk_nhds hCommon)
    rw [tsub_self] at ht
    apply ht.congr'
    filter_upwards [hp] with i hi
    exact (lintegral_remainingDensityMeasure hi hq f (hCommonFinite i)).symm
  have hDifference₂ : Tendsto (fun i => ∫⁻ x, f x ∂remainingDensityMeasure q (p i)) l (𝓝 0) := by
    have hConst : Tendsto (fun _ : ι => M) l (𝓝 M) := tendsto_const_nhds
    have ht : Tendsto (fun i => M - (∫⁻ x, f x ∂commonDensityMeasure (p i) q)) l (𝓝 (M - M)) :=
      (ENNReal.tendsto_sub (Or.inl hFinite)).comp (hConst.prodMk_nhds hCommon)
    rw [tsub_self] at ht
    apply ht.congr'
    filter_upwards [hp] with i hi
    have hFin : (∫⁻ x, f x ∂commonDensityMeasure q (p i)) ≠ ∞ := by
      rw [commonDensityMeasure_comm q (p i)]
      exact hCommonFinite i
    rw [lintegral_remainingDensityMeasure hq hi f hFin, commonDensityMeasure_comm q (p i)]
  have hUpper := ENNReal.Tendsto.const_mul (hDifference₁.add hDifference₂)
    (a := 2) (Or.inr (by simp))
  simp only [add_zero, mul_zero] at hUpper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hProb, hp] with i hProbI hpi
  let := hProbI
  exact lintegral_densityCoupling_sq_sub_le hpi hq

end SineBetaMom

end
