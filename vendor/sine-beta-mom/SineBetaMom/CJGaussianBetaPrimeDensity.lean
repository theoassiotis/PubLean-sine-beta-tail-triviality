module

public import SineBetaMom.CJHyperbolicMomentsBetaPrime
public import SineBetaMom.ChartDensityChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The vertical increment in standard Gaussian coordinates. -/
noncomputable def cjGaussianBetaPrimeScale (s y : ℝ) : ℝ :=
  Real.sqrt (s / 2) * (y - 1)

/-- The affine image density on all of ℝ for the real-tilt vertical coordinate. -/
noncomputable def cjGaussianBetaPrimeDensity (s δ z : ℝ) : ℝ :=
  let y := 1 + z / Real.sqrt (s / 2)
  if 0 < y then (Real.sqrt (s / 2))⁻¹ * cjBetaPrimeDensity s (s + 2 * δ + 1) y else 0

/-- The vertical law after centering at one and scaling by `sqrt (s / 2)`. -/
noncomputable def cjGaussianBetaPrimeLaw (s δ : ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (cjGaussianBetaPrimeDensity s δ z))

theorem measurable_cjGaussianBetaPrimeScale (s : ℝ) :
    Measurable (cjGaussianBetaPrimeScale s) := by
  unfold cjGaussianBetaPrimeScale
  fun_prop

private theorem measurable_cjGaussianBetaPrime_baseDensity (s t : ℝ) :
    Measurable (cjBetaPrimeDensity s t) := by
  unfold cjBetaPrimeDensity
  fun_prop

theorem measurable_cjGaussianBetaPrimeDensity (s δ : ℝ) :
    Measurable (cjGaussianBetaPrimeDensity s δ) := by
  let y (z : ℝ) := 1 + z / Real.sqrt (s/2)
  have hy : Measurable y := by dsimp [y]; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hy)
    (((measurable_cjGaussianBetaPrime_baseDensity s (s+2*δ+1)).comp hy).const_mul _) measurable_const

theorem cjGaussianBetaPrimeDensity_nonneg {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (z : ℝ) :
    0 ≤ cjGaussianBetaPrimeDensity s δ z := by
  dsimp only [cjGaussianBetaPrimeDensity]
  split_ifs with hy
  · unfold cjBetaPrimeDensity
    have ha : 0 < s + 2 * δ + 1 := by positivity
    have hb : 0 < s + (s + 2 * δ + 1) := by positivity
    have hG := Real.Gamma_pos_of_pos hs
    have hGa := Real.Gamma_pos_of_pos ha
    have hGb := Real.Gamma_pos_of_pos hb
    positivity
  · exact le_rfl

private noncomputable def cjGaussianBetaPrimeAffine (s : ℝ) (hs : 0 < s) : ℝ ≃ᵐ ℝ where
  toFun := cjGaussianBetaPrimeScale s
  invFun z := 1 + z / Real.sqrt (s/2)
  left_inv y := by
    have ha : Real.sqrt (s/2) ≠ 0 := (Real.sqrt_pos_of_pos (by positivity)).ne'
    unfold cjGaussianBetaPrimeScale
    field_simp
    ring
  right_inv z := by
    have ha : Real.sqrt (s/2) ≠ 0 := (Real.sqrt_pos_of_pos (by positivity)).ne'
    unfold cjGaussianBetaPrimeScale
    field_simp
    ring
  measurable_toFun := measurable_cjGaussianBetaPrimeScale s
  measurable_invFun := by
    change Measurable (fun z : ℝ => 1 + z / Real.sqrt (s/2))
    fun_prop

private theorem map_volume_cjGaussianBetaPrimeScale {s : ℝ} (hs : 0 < s) :
    (volume : Measure ℝ).map (cjGaussianBetaPrimeScale s) =
      ENNReal.ofReal ((Real.sqrt (s/2))⁻¹) • volume := by
  let a := Real.sqrt (s/2)
  have ha : 0 < a := Real.sqrt_pos_of_pos (by positivity)
  change (volume : Measure ℝ).map ((fun y : ℝ => a*y) ∘ (fun y : ℝ => y-1)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  have hShift : (volume : Measure ℝ).map (fun y : ℝ => y-1) = volume := by
    simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-1)
  rw [hShift, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha)]

/-- Exact pushforward from the positive half-line Beta-prime law, including
the Jacobian and the entire support condition. -/
theorem map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (cjBetaPrimeLaw s (s + 2 * δ + 1)).map (cjGaussianBetaPrimeScale s) =
      cjGaussianBetaPrimeLaw s δ := by
  let a := Real.sqrt (s/2)
  have ha : 0 < a := Real.sqrt_pos_of_pos (by positivity)
  let f := (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (cjBetaPrimeDensity s (s+2*δ+1) y))
  have hf : Measurable f := (measurable_cjGaussianBetaPrime_baseDensity s (s+2*δ+1)).ennreal_ofReal.indicator
    measurableSet_Ioi
  let e := cjGaussianBetaPrimeAffine s hs
  have hMap : (volume : Measure ℝ).map e = ENNReal.ofReal a⁻¹ • volume :=
    map_volume_cjGaussianBetaPrimeScale hs
  have hDensity : cjBetaPrimeLaw s (s+2*δ+1) = volume.withDensity f :=
    (withDensity_indicator (μ := volume) measurableSet_Ioi _).symm
  change (cjBetaPrimeLaw s (s+2*δ+1)).map e = _
  rw [hDensity, map_withDensity_chartEquiv e volume hf, hMap, withDensity_smul_measure,
    ← withDensity_smul _ (hf.comp e.symm.measurable), cjGaussianBetaPrimeLaw]
  congr 1
  funext z
  change ENNReal.ofReal a⁻¹ * f (1 + z/a) = ENNReal.ofReal (cjGaussianBetaPrimeDensity s δ z)
  by_cases hy : 0 < 1 + z/a
  · rw [show cjGaussianBetaPrimeDensity s δ z = a⁻¹ * cjBetaPrimeDensity s (s+2*δ+1) (1+z/a)
      from ite_eq_left hy]
    rw [show f (1+z/a) = ENNReal.ofReal (cjBetaPrimeDensity s (s+2*δ+1) (1+z/a))
      from indicator_of_mem hy _, ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  · rw [show cjGaussianBetaPrimeDensity s δ z = 0 from ite_eq_right hy,
      show f (1+z/a) = 0 from indicator_of_notMem hy _, mul_zero, ENNReal.ofReal_zero]

theorem measurePreserving_cjGaussianBetaPrimeScale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    MeasurePreserving (cjGaussianBetaPrimeScale s) (cjBetaPrimeLaw s (s + 2 * δ + 1))
      (cjGaussianBetaPrimeLaw s δ) :=
  ⟨measurable_cjGaussianBetaPrimeScale s, map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale hs δ⟩

theorem cjGaussianBetaPrimeLaw_isProbabilityMeasure {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (cjGaussianBetaPrimeLaw s δ) := by
  let : IsProbabilityMeasure (cjBetaPrimeLaw s (s+2*δ+1)) :=
    cjBetaPrimeLaw_isProbabilityMeasure hs (by positivity)
  rw [← map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale hs δ]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_cjGaussianBetaPrimeScale s).aemeasurable).2 inferInstance

theorem lintegral_cjGaussianBetaPrimeDensity {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) :
    (∫⁻ z, ENNReal.ofReal (cjGaussianBetaPrimeDensity s δ z)) = 1 := by
  let : IsProbabilityMeasure (cjGaussianBetaPrimeLaw s δ) :=
    cjGaussianBetaPrimeLaw_isProbabilityMeasure hs hδ
  have h : cjGaussianBetaPrimeLaw s δ univ = 1 := measure_univ
  rwa [cjGaussianBetaPrimeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

end SineBetaMom

end
