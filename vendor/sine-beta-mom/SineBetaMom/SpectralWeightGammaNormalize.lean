module

public import SineBetaMom.SpectralWeightGammaNormalizeDensity
public import SineBetaMom.SpectralWeightGammaNormalizeOPUC

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

noncomputable def spectralGammaNormalizeChartLaw (a : ℝ) (n : ℕ) :
    Measure (Fin (n + 1) → ℝ) :=
  (spectralGammaNormalizeTargetLaw a n).map (spectralGammaNormalizeCoordinateEquiv n).symm

theorem spectralGammaNormalizeChartLaw_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsProbabilityMeasure (spectralGammaNormalizeChartLaw a n) := by
  let _ := spectralGammaNormalizeTargetLaw_isProbabilityMeasure ha n
  exact (Measure.isProbabilityMeasure_map_iff
    (spectralGammaNormalizeCoordinateEquiv n).symm.measurable.aemeasurable).mpr inferInstance

theorem spectralGammaNormalizeChartLaw_eq_withDensity {a : ℝ} (ha : 0 < a) (n : ℕ) :
    spectralGammaNormalizeChartLaw a n =
      (volume.restrict (spectralGammaNormalizeDomain n)).withDensity
        (fun x => ENNReal.ofReal
          (spectralGammaNormalizeTargetDensity a (spectralGammaNormalizeCoordinateEquiv n x))) := by
  let e := spectralGammaNormalizeCoordinateEquiv n
  have hV : (volume : Measure (ℝ × SpectralWeightCoordinates n)).map e.symm = volume :=
    (volume_preserving_spectralGammaNormalizeCoordinateEquiv n).symm.map_eq
  have hDom : e.symm ⁻¹' spectralGammaNormalizeDomain n = Ioi 0 ×ˢ spectralSimplex n := by
    ext p
    change e (e.symm p) ∈ (Ioi 0 ×ˢ spectralSimplex n) ↔ p ∈ (Ioi 0 ×ˢ spectralSimplex n)
    rw [e.apply_symm_apply]
  have hS : MeasurableSet (spectralGammaNormalizeDomain n) :=
    (measurableSet_Ioi.prod (measurableSet_spectralSimplex n)).preimage e.measurable
  unfold spectralGammaNormalizeChartLaw
  rw [spectralGammaNormalizeTargetLaw_eq_withDensity ha,
    map_withDensity_chartEquiv _ _ (measurable_spectralGammaNormalizeTargetDensity a n).ennreal_ofReal,
    ← hDom, ← Measure.restrict_map e.symm.measurable hS, hV]
  rfl

theorem map_spectralGammaUnnormalizeChart {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (spectralGammaNormalizeChartLaw a n).map spectralGammaUnnormalizeChart =
      spectralGammaRawWeightLaw a (n + 1) := by
  let e := spectralGammaNormalizeCoordinateEquiv n
  let f (x : Fin (n + 1) → ℝ) := ENNReal.ofReal (spectralGammaNormalizeTargetDensity a (e x))
  let g (w : Fin (n + 1) → ℝ) := ENNReal.ofReal (∏ i, gammaPDFReal a 1 (w i))
  have hS : MeasurableSet (spectralGammaNormalizeDomain n) :=
    (measurableSet_Ioi.prod (measurableSet_spectralSimplex n)).preimage e.measurable
  have hT : Measurable spectralGammaUnnormalizeChart :=
    ((continuous_spectralGammaUnnormalize n).measurable).comp e.measurable
  have hInj : InjOn spectralGammaUnnormalizeChart (spectralGammaNormalizeDomain n) := by
    intro x hx y hy hxy
    apply e.injective
    have hx' : (e x).1 ≠ 0 := (show 0 < (e x).1 from hx.1).ne'
    have hy' : (e y).1 ≠ 0 := (show 0 < (e y).1 from hy.1).ne'
    have h := congrArg spectralGammaNormalize hxy
    change spectralGammaNormalize (spectralGammaUnnormalize (e x)) =
      spectralGammaNormalize (spectralGammaUnnormalize (e y)) at h
    rw [spectralGammaNormalize_unnormalize hx', spectralGammaNormalize_unnormalize hy'] at h
    exact h
  have hInto : MapsTo spectralGammaUnnormalizeChart (spectralGammaNormalizeDomain n)
      (spectralGammaPositiveWeightSet (n + 1)) :=
    fun _ hx => spectralGammaUnnormalize_mem hx
  have hf : Measurable f :=
    (measurable_spectralGammaNormalizeTargetDensity a n).ennreal_ofReal.comp e.measurable
  have hg : Measurable g := (Finset.measurable_prod _ fun i _ =>
    (measurable_gammaPDFReal _ _).comp (measurable_pi_apply i)).ennreal_ofReal
  have hSource : spectralGammaNormalizeChartLaw a n =
      (volume.restrict (spectralGammaNormalizeDomain n)).withDensity f :=
    spectralGammaNormalizeChartLaw_eq_withDensity ha n
  have hTarget : spectralGammaRawWeightLaw a (n + 1) =
      (volume.restrict (spectralGammaPositiveWeightSet (n + 1))).withDensity g := by
    rw [spectralGammaRawWeightLaw_eq_withDensity ha, spectralGammaRawWeightVolume_eq_restrict]
  let _ : IsProbabilityMeasure ((volume.restrict (spectralGammaNormalizeDomain n)).withDensity f) := by
    rw [← hSource]
    exact spectralGammaNormalizeChartLaw_isProbabilityMeasure ha n
  let _ : IsProbabilityMeasure
      ((volume.restrict (spectralGammaPositiveWeightSet (n + 1))).withDensity g) := by
    rw [← hTarget]
    exact spectralGammaRawWeightLaw_isProbabilityMeasure ha (n + 1)
  rw [hSource, hTarget]
  apply map_chartDensity_eq hS hT hInj hInto
    (fun x _ => (hasFDerivAt_spectralGammaUnnormalizeChart x).hasFDerivWithinAt) hf hg
  intro x hx
  have hMass : 0 < x (Fin.last n) := hx.1
  rw [det_spectralGammaUnnormalizeDeriv, abs_of_nonneg (pow_nonneg hMass.le n)]
  change ENNReal.ofReal (spectralGammaNormalizeTargetDensity a (e x)) =
    ENNReal.ofReal (x (Fin.last n) ^ n) *
      ENNReal.ofReal (∏ i, gammaPDFReal a 1 (spectralGammaUnnormalize (e x) i))
  rw [spectralGammaNormalize_density_identity ha hx]
  rw [← ENNReal.ofReal_mul (pow_nonneg hMass.le n)]
  congr 1

/-- Independent Gamma raw weights split exactly into their independent total
mass and symmetric Dirichlet proportions, in free Lebesgue simplex coordinates. -/
theorem map_spectralGammaNormalize {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (spectralGammaRawWeightLaw a (n + 1)).map spectralGammaNormalize =
      spectralGammaNormalizeTargetLaw a n := by
  let e := spectralGammaNormalizeCoordinateEquiv n
  have hT : Measurable spectralGammaUnnormalizeChart :=
    ((continuous_spectralGammaUnnormalize n).measurable).comp e.measurable
  have hAE : ∀ᵐ x ∂spectralGammaNormalizeChartLaw a n, x ∈ spectralGammaNormalizeDomain n := by
    rw [spectralGammaNormalizeChartLaw_eq_withDensity ha]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem ((measurableSet_Ioi.prod (measurableSet_spectralSimplex n)).preimage e.measurable))
  rw [← map_spectralGammaUnnormalizeChart ha n,
    Measure.map_map (measurable_spectralGammaNormalize n) hT]
  calc
    _ = (spectralGammaNormalizeChartLaw a n).map e := by
      apply Measure.map_congr
      filter_upwards [hAE] with x hx
      exact spectralGammaNormalize_unnormalize (show (e x).1 ≠ 0 from (show 0 < (e x).1 from hx.1).ne')
    _ = _ := by
      rw [spectralGammaNormalizeChartLaw, Measure.map_map e.measurable e.symm.measurable]
      simp

/-- The beta/2 specialization used by Li–Valkó's finite spectral law. -/
theorem measurePreserving_spectralGammaNormalize {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving spectralGammaNormalize (spectralGammaRawWeightLaw (β / 2) (n + 1))
      ((gammaMeasure (((n + 1 : ℕ) : ℝ) * (β / 2)) 1).prod (spectralWeightLaw (β / 2) n)) :=
  ⟨measurable_spectralGammaNormalize n, map_spectralGammaNormalize (half_pos hβ) n⟩


theorem spectralGammaRawWeightLaw_ae_positive {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᵐ w ∂spectralGammaRawWeightLaw a N, w ∈ spectralGammaPositiveWeightSet N := by
  rw [spectralGammaRawWeightLaw_eq_withDensity ha, spectralGammaRawWeightVolume_eq_restrict]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_spectralGammaPositiveWeightSet N).measurableSet)

/-- The restored final proportion agrees with normalization of every raw weight. -/
theorem spectralWeights_spectralGammaNormalize {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : (∑ i, w i) ≠ 0) :
    spectralWeights (spectralGammaNormalize w).2 = normalizedSpectralGammaWeights w := by
  funext i
  change spectralWeights (spectralGammaNormalize w).2 i = w i / ∑ j, w j
  apply (eq_div_iff hw).mpr
  have h := congrFun (spectralGammaUnnormalize_normalize hw) i
  change (∑ j, w j) * spectralWeights (spectralGammaNormalize w).2 i = w i at h
  simpa only [mul_comm] using h

theorem finiteVerblunsky_spectralGammaNormalize {n : ℕ} (z : Fin (n + 1) → ℂ)
    {w : Fin (n + 1) → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteVerblunsky z (spectralWeights (spectralGammaNormalize w).2) j =
      finiteVerblunsky z w j := by
  rw [spectralWeights_spectralGammaNormalize hw]
  exact finiteVerblunsky_normalizedSpectralGammaWeights z hw j

theorem finiteOPUCPolynomial_spectralGammaNormalize {n : ℕ} (z : Fin (n + 1) → ℂ)
    {w : Fin (n + 1) → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteOPUCPolynomial z (spectralWeights (spectralGammaNormalize w).2) j =
      finiteOPUCPolynomial z w j := by
  rw [spectralWeights_spectralGammaNormalize hw]
  exact finiteOPUCPolynomial_normalizedSpectralGammaWeights z hw j

/-- The normalized free coordinates alone have exactly the symmetric Dirichlet law. -/
theorem measurePreserving_spectralGammaProportions {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MeasurePreserving (fun w : Fin (n + 1) → ℝ => (spectralGammaNormalize w).2)
      (spectralGammaRawWeightLaw a (n + 1)) (spectralWeightLaw a n) := by
  let _ := isProbabilityMeasure_gammaMeasure
    (mul_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity) ha) zero_lt_one
  let _ := spectralWeightLaw_isProbabilityMeasure ha n
  have hN : MeasurePreserving spectralGammaNormalize (spectralGammaRawWeightLaw a (n + 1))
      (spectralGammaNormalizeTargetLaw a n) :=
    ⟨measurable_spectralGammaNormalize n, map_spectralGammaNormalize ha n⟩
  exact measurePreserving_snd.comp hN

/-- The total mass has the Gamma law with the sum of all shape parameters. -/
theorem measurePreserving_spectralGammaMass {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MeasurePreserving (fun w : Fin (n + 1) → ℝ => ∑ i, w i)
      (spectralGammaRawWeightLaw a (n + 1)) (gammaMeasure (((n + 1 : ℕ) : ℝ) * a) 1) := by
  let _ := spectralWeightLaw_isProbabilityMeasure ha n
  let _ := isProbabilityMeasure_gammaMeasure
    (mul_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity) ha) zero_lt_one
  have hN : MeasurePreserving spectralGammaNormalize (spectralGammaRawWeightLaw a (n + 1))
      (spectralGammaNormalizeTargetLaw a n) :=
    ⟨measurable_spectralGammaNormalize n, map_spectralGammaNormalize ha n⟩
  exact measurePreserving_fst.comp hN

/-- Independence follows from the exact product pushforward, rather than
from a separate assumption about the normalized masses. -/
theorem indepFun_spectralGammaMass_proportions {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IndepFun (fun w : Fin (n + 1) → ℝ => ∑ i, w i)
      (fun w => (spectralGammaNormalize w).2) (spectralGammaRawWeightLaw a (n + 1)) := by
  let _ := spectralGammaRawWeightLaw_isProbabilityMeasure ha (n + 1)
  have hM := measurePreserving_spectralGammaMass ha n
  have hP := measurePreserving_spectralGammaProportions ha n
  apply (indepFun_iff_map_prod_eq_prod_map_map hM.measurable.aemeasurable hP.measurable.aemeasurable).mpr
  rw [hM.map_eq, hP.map_eq]
  exact map_spectralGammaNormalize ha n

end SineBetaMom

end
