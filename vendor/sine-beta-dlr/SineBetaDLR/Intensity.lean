module

public import SineBetaDLR.StructuralStatements
public import SineBetaDLR.ConfigurationLaws
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The expected counting measure of a point process. -/
def intensityMeasure (P : PointProcess) : Measure ℝ :=
  (P : Measure Configuration).bind Configuration.measure

theorem intensityMeasure_apply (P : PointProcess) {s : Set ℝ} (hs : MeasurableSet s) :
    intensityMeasure P s = ∫⁻ γ, γ.measure s ∂(P : Measure Configuration) :=
  Measure.bind_apply hs Configuration.measurable_measure.aemeasurable

theorem intensityMeasure_map_sub {P : PointProcess} (hP : IsStationary P) (t : ℝ) :
    (intensityMeasure P).map (fun x : ℝ => x - t) = intensityMeasure P := by
  rw [intensityMeasure, Measure.map_bind (g := fun x : ℝ => x - t) Configuration.measurable_measure.aemeasurable
    (measurable_id.sub_const t).aemeasurable]
  change (P : Measure Configuration).bind (fun γ => (γ.translate t).measure) = _
  rw [← Measure.bind_map (Configuration.measurable_translate t).aemeasurable
    Configuration.measurable_measure.aemeasurable, hP t]

theorem intensityMeasure_isAddLeftInvariant {P : PointProcess} (hP : IsStationary P) :
    Measure.IsAddLeftInvariant (intensityMeasure P) := by
  constructor
  intro t
  have heq : (fun x : ℝ => t + x) = fun x : ℝ => x - (-t) := by
    funext x
    ring
  rw [heq]
  exact intensityMeasure_map_sub hP (-t)

/-- A finite discrepancy second moment already makes the expected number of
particles in each compact interval finite. -/
theorem intensityMeasure_Icc_lt_top {P : PointProcess} (hD : LinearCountDiscrepancy P)
    {a b : ℝ} (hab : a ≤ b) : intensityMeasure P (Icc a b) < ⊤ := by
  obtain ⟨C, _hC, hCbound⟩ := hD
  let d : Configuration → ℝ := fun γ => (γ.count (Icc a b) : ℝ) - (b - a)
  have hd : Measurable d :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const (b - a)
  have hbound : intensityMeasure P (Icc a b) ≤
      countDiscrepancySecondMoment P a b + ENNReal.ofReal (b - a + 1) := by
    rw [intensityMeasure_apply P measurableSet_Icc]
    calc
      (∫⁻ γ, γ.measure (Icc a b) ∂(P : Measure Configuration)) ≤
          ∫⁻ γ, ENNReal.ofReal (d γ ^ 2) + ENNReal.ofReal (b - a + 1)
            ∂(P : Measure Configuration) := by
        apply lintegral_mono
        intro γ
        change γ.measure (Icc a b) ≤ ENNReal.ofReal (d γ ^ 2) + ENNReal.ofReal (b - a + 1)
        rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
        have hreal : (γ.count (Icc a b) : ℝ) ≤ d γ ^ 2 + (b - a + 1) := by
          dsimp [d]
          nlinarith [sq_nonneg ((γ.count (Icc a b) : ℝ) - (b - a) - 1 / 2)]
        calc
          (γ.count (Icc a b) : ℝ≥0∞) = ENNReal.ofReal (γ.count (Icc a b) : ℝ) := by simp
          _ ≤ ENNReal.ofReal (d γ ^ 2 + (b - a + 1)) := ENNReal.ofReal_le_ofReal hreal
          _ = _ := ENNReal.ofReal_add (sq_nonneg _) (by linarith)
      _ = _ := by rw [lintegral_add_left (hd.pow_const 2).ennreal_ofReal]; simp [d, countDiscrepancySecondMoment]
  apply hbound.trans_lt
  apply ENNReal.add_lt_top.mpr
  exact ⟨(hCbound a b hab).trans_lt ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

theorem intensityMeasure_finiteOnCompacts {P : PointProcess} (hD : LinearCountDiscrepancy P) :
    IsFiniteMeasureOnCompacts (intensityMeasure P) := by
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hsub : K ⊆ Icc (-|R|) |R| := by
    intro x hx
    have hxR : |x| ≤ |R| := (hR x hx).trans (le_abs_self R)
    exact abs_le.mp hxR
  exact (measure_mono hsub).trans_lt (intensityMeasure_Icc_lt_top hD
    ((neg_nonpos.mpr (abs_nonneg R)).trans (abs_nonneg R)))

/-- Stationarity and local finiteness make the intensity a scalar multiple of
Lebesgue measure. -/
theorem intensityMeasure_eq_smul_volume {P : PointProcess} (hS : IsStationary P)
    (hD : LinearCountDiscrepancy P) :
    ∃ c : ℝ≥0, intensityMeasure P = c • (volume : Measure ℝ) := by
  have := intensityMeasure_finiteOnCompacts hD
  have := intensityMeasure_isAddLeftInvariant hS
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (intensityMeasure P) volume⟩

private theorem lintegral_count_Icc (P : PointProcess) (a b : ℝ) :
    (∫⁻ γ, ENNReal.ofReal (γ.count (Icc a b) : ℝ) ∂(P : Measure Configuration)) =
      intensityMeasure P (Icc a b) := by
  rw [intensityMeasure_apply P measurableSet_Icc]
  apply lintegral_congr
  intro γ
  rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
  simp

theorem integrable_count_Icc {P : PointProcess} (hD : LinearCountDiscrepancy P)
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun γ : Configuration => (γ.count (Icc a b) : ℝ))
      (P : Measure Configuration) := by
  have hf : Measurable (fun γ : Configuration => (γ.count (Icc a b) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)
  apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ (fun γ => Nat.cast_nonneg _))).mp
  rw [lintegral_count_Icc]
  exact (intensityMeasure_Icc_lt_top hD hab).ne

theorem integral_count_Icc (P : PointProcess) (a b : ℝ) :
    (∫ γ : Configuration, (γ.count (Icc a b) : ℝ) ∂(P : Measure Configuration)) =
      (intensityMeasure P (Icc a b)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun γ => Nat.cast_nonneg _))]
  · rw [lintegral_count_Icc]
  · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).aestronglyMeasurable

private theorem sq_integral_le_integral_sq_probability {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let t := ∫ x, f x ∂μ
  have hle := integral_mono ((hf.const_mul (2 * t)).sub (integrable_const (t ^ 2))) hsq
    (fun x => show 2 * t * f x - t ^ 2 ≤ f x ^ 2 by nlinarith [sq_nonneg (f x - t)])
  change (∫ x, 2 * t * f x - t ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ at hle
  rw [integral_sub (hf.const_mul (2 * t)) (integrable_const (t ^ 2)),
    integral_const_mul, integral_const] at hle
  simp only [probReal_univ, one_smul] at hle
  dsimp [t] at hle
  nlinarith

/-- The squared mean discrepancy is bounded by its second moment. -/
theorem sq_mean_countDiscrepancy_le {P : PointProcess} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * (b - a)))
    {a b : ℝ} (hab : a ≤ b) :
    ((∫ γ : Configuration, (γ.count (Icc a b) : ℝ) ∂(P : Measure Configuration)) -
      (b - a)) ^ 2 ≤ C * (b - a) := by
  let d : Configuration → ℝ := fun γ => (γ.count (Icc a b) : ℝ) - (b - a)
  have hd : Measurable d :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const (b - a)
  have hdi : Integrable d (P : Measure Configuration) :=
    (integrable_count_Icc ⟨C, hC, hbound⟩ hab).sub (integrable_const _)
  have hmoment : countDiscrepancySecondMoment P a b < ⊤ :=
    (hbound a b hab).trans_lt ENNReal.ofReal_lt_top
  have hd2i : Integrable (fun γ => d γ ^ 2) (P : Measure Configuration) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hd.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun γ => sq_nonneg (d γ)))).mp
    exact hmoment.ne
  have hsq := sq_integral_le_integral_sq_probability hdi hd2i
  have hint : (∫ γ, d γ ^ 2 ∂(P : Measure Configuration)) =
      (countDiscrepancySecondMoment P a b).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun γ => sq_nonneg (d γ)))
      (hd.pow_const 2).aestronglyMeasurable
  have hmean : (∫ γ, d γ ∂(P : Measure Configuration)) =
      (∫ γ : Configuration, (γ.count (Icc a b) : ℝ) ∂(P : Measure Configuration)) - (b - a) := by
    rw [show d = (fun γ : Configuration => (γ.count (Icc a b) : ℝ)) - (fun _ => b - a) from rfl,
      integral_sub' (integrable_count_Icc ⟨C, hC, hbound⟩ hab) (integrable_const _)]
    simp
  rw [hmean, hint] at hsq
  apply hsq.trans
  have h := ENNReal.toReal_mono (by finiteness) (hbound a b hab)
  simpa [ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hab))] using h

private theorem scalar_eq_one_of_discrepancy_bound {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L : ℝ, 0 < L → (c * L - L) ^ 2 ≤ C * L) : c = 1 := by
  by_contra hc
  have hsq : 0 < (c - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
  let L := (C + 1) / (c - 1) ^ 2
  have hL : 0 < L := div_pos (by linarith) hsq
  have hle : (c - 1) ^ 2 * L ≤ C := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      ((c - 1) ^ 2 * L) * L = (c * L - L) ^ 2 := by ring
      _ ≤ C * L := h L hL
  have hidentity : (c - 1) ^ 2 * L = C + 1 := by
    dsimp [L]
    field_simp
  rw [hidentity] at hle
  linarith

/-- The intensity measure is exactly Lebesgue measure once stationarity and the
explicit linear discrepancy second-moment bound are known. -/
theorem intensityMeasure_eq_volume_of_stationary_linearCountDiscrepancy {P : PointProcess}
    (hS : IsStationary P) (hD : LinearCountDiscrepancy P) :
    intensityMeasure P = (volume : Measure ℝ) := by
  obtain ⟨c, hc⟩ := intensityMeasure_eq_smul_volume hS hD
  obtain ⟨C, hC, hbound⟩ := hD
  have hmean (L : ℝ) (hL : 0 ≤ L) :
      (∫ γ : Configuration, (γ.count (Icc 0 L) : ℝ) ∂(P : Measure Configuration)) =
        (c : ℝ) * L := by
    rw [integral_count_Icc, hc, Measure.smul_apply, Real.volume_Icc]
    simp [ENNReal.smul_def, ENNReal.toReal_ofReal hL]
  have hc_real : (c : ℝ) = 1 := by
    apply scalar_eq_one_of_discrepancy_bound hC
    intro L hL
    have h := sq_mean_countDiscrepancy_le hC hbound (a := 0) (b := L) hL.le
    rw [hmean L hL.le] at h
    simpa using h
  have hc_one : c = 1 := NNReal.coe_injective hc_real
  simpa [hc_one] using hc

/-- A stationary process with the explicit linear discrepancy second-moment
bound has unit intensity (the implication in Proposition 2.7(b)). -/
theorem unitIntensity_of_stationary_linearCountDiscrepancy {P : PointProcess}
    (hS : IsStationary P) (hD : LinearCountDiscrepancy P) : UnitIntensity P := by
  intro B hB _hBb
  rw [← intensityMeasure_apply P hB,
    intensityMeasure_eq_volume_of_stationary_linearCountDiscrepancy hS hD]

end
end SineBetaDLR

end
