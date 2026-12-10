module

public import SineBetaMom.CayleyWeight
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

private noncomputable def cayleyAngleChart {N : ℕ} (u : Angles N) : Angles N :=
  fun j => cayleyAngle (u j)

private noncomputable def cayleyAngleBox (N : ℕ) : Set (Angles N) :=
  univ.pi fun _ => Ioo 0 (2 * Real.pi)

private noncomputable def cayleyCoordinateDerivative (u : ℝ) : ℝ →L[ℝ] ℝ :=
  (-2 / (1 + u ^ 2)) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def cayleyChartDerivative {N : ℕ} (u : Angles N) :
    Angles N →L[ℝ] Angles N :=
  ContinuousLinearMap.pi fun j =>
    (cayleyCoordinateDerivative (u j)).comp (ContinuousLinearMap.proj j)

private theorem hasFDerivAt_cayleyAngleChart {N : ℕ} (u : Angles N) :
    HasFDerivAt cayleyAngleChart (cayleyChartDerivative u) u := by
  apply hasFDerivAt_pi.mpr
  intro j
  have h : HasFDerivAt cayleyAngle (cayleyCoordinateDerivative (u j)) (u j) := by
    convert (hasDerivAt_cayleyAngle (u j)).hasFDerivAt using 1
    ext
    simp [cayleyCoordinateDerivative, mul_comm]
  exact h.comp u (hasFDerivAt_apply j u)

private theorem abs_det_cayleyChartDerivative {N : ℕ} (u : Angles N) :
    |(cayleyChartDerivative u).det| = ∏ j, 2 / (1 + (u j) ^ 2) := by
  have hCoe : (cayleyChartDerivative u).toLinearMap =
      LinearMap.pi (fun j => (cayleyCoordinateDerivative (u j)).toLinearMap.comp
        (LinearMap.proj j : Angles N →ₗ[ℝ] ℝ)) := by
    ext f j
    rfl
  rw [ContinuousLinearMap.det, hCoe, LinearMap.det_pi, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  change |LinearMap.det ((-2 / (1 + u j ^ 2)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))| = _
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one, abs_div,
    abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_pos (by positivity)]

private theorem injective_cayleyAngleChart {N : ℕ} : Function.Injective (@cayleyAngleChart N) := by
  intro u v h
  funext j
  exact injective_cayleyAngle (congrFun h j)

private theorem image_cayleyAngleChart (N : ℕ) :
    (@cayleyAngleChart N) '' (univ : Set (Angles N)) = cayleyAngleBox N := by
  ext θ
  constructor
  · rintro ⟨u, _, rfl⟩ j _
    exact cayleyAngle_mem (u j)
  · intro hθ
    exact ⟨fun j => cayleyCoordinate (θ j), mem_univ _, funext fun j =>
      cayleyAngle_cayleyCoordinate (hθ j (mem_univ _))⟩

private theorem referenceAnglesVolume_eq_cayleyAngleBox (N : ℕ) :
    referenceAnglesVolume N = volume.restrict (cayleyAngleBox N) :=
  referenceAnglesVolume_eq_restrict_openBox N

/-- Normalizer for the labelled real Hua–Pickrell law at real tilt. -/
noncomputable def cayleyHuaPickrellZ (β δ : ℝ) (N : ℕ) : ℝ :=
  ∫ u : Angles N, cayleyHuaPickrellWeight β δ u

/-- Hua–Pickrell law on labelled real coordinates. -/
noncomputable def cayleyHuaPickrellLaw (β δ : ℝ) (N : ℕ) : Measure (Angles N) :=
  volume.withDensity fun u => ENNReal.ofReal
    (cayleyHuaPickrellWeight β δ u / cayleyHuaPickrellZ β δ N)

private theorem jacobiZ_reference_eq_cayleyHuaPickrellZ (β δ : ℝ) (N : ℕ) :
    (∫ θ, jacobiWeight β δ θ ∂referenceAnglesVolume N) =
      cayleyHuaPickrellFactor β δ N * cayleyHuaPickrellZ β δ N := by
  rw [referenceAnglesVolume_eq_cayleyAngleBox, ← image_cayleyAngleChart,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun x _ => (hasFDerivAt_cayleyAngleChart x).hasFDerivWithinAt)
      injective_cayleyAngleChart.injOn, Measure.restrict_univ, cayleyHuaPickrellZ, ← integral_const_mul]
  simp only [abs_det_cayleyChartDerivative, smul_eq_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    change (∏ j, 2 / (1 + (x j) ^ 2)) * jacobiWeight β δ (fun j => cayleyAngle (x j)) = _
    rw [mul_comm]
    exact jacobiWeight_cayleyAngle_mul_jacobian β δ x))

theorem measurable_cayleyHuaPickrellWeight {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) :
    Measurable (cayleyHuaPickrellWeight (N := N) β δ) := by
  unfold cayleyHuaPickrellWeight
  apply Continuous.measurable
  apply Continuous.mul
  · exact continuous_pairProduct fun i j =>
      (((continuous_apply i).sub (continuous_apply j)).abs.rpow_const fun _ => Or.inr hβ)
  · refine continuous_finsetProd _ fun i _ => ?_
    apply Continuous.rpow_const (continuous_const.add ((continuous_apply i).pow 2))
    intro x
    exact Or.inl (show 0 < (1 : ℝ) + (x i)^2 by positivity).ne'

private theorem measurable_cayleyAngleChart {N : ℕ} : Measurable (@cayleyAngleChart N) :=
  Measurable.of_eval fun j => continuous_cayleyAngle.measurable.comp (measurable_pi_apply j)

private theorem map_cayleyAngleChart_eq_referenceJacobi {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (N : ℕ) :
    (cayleyHuaPickrellLaw β δ N).map cayleyAngleChart =
      (referenceAnglesVolume N).withDensity
        (fun θ => ENNReal.ofReal (jacobiWeight β δ θ /
          ∫ η, jacobiWeight β δ η ∂referenceAnglesVolume N)) := by
  let W (θ : Angles N) := ENNReal.ofReal (jacobiWeight β δ θ /
    (∫ η, jacobiWeight β δ η ∂referenceAnglesVolume N))
  have hW : Measurable W :=
    ((continuous_jacobiWeight hβ hδ N).measurable.div_const _).ennreal_ofReal
  have hA : Measurable (@cayleyAngleChart N) := measurable_cayleyAngleChart
  let V (u : Angles N) := ENNReal.ofReal (cayleyHuaPickrellWeight β δ u / cayleyHuaPickrellZ β δ N)
  have hV : Measurable V := ((measurable_cayleyHuaPickrellWeight hβ δ).div_const _).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro ψ hψ
  rw [cayleyHuaPickrellLaw, lintegral_map hψ hA]
  change (∫⁻ u, (ψ ∘ cayleyAngleChart) u ∂volume.withDensity V) =
    ∫⁻ θ, ψ θ ∂(referenceAnglesVolume N).withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hV (hψ.comp hA),
    lintegral_withDensity_eq_lintegral_mul _ hW hψ,
    referenceAnglesVolume_eq_cayleyAngleBox, ← image_cayleyAngleChart,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
      (fun x _ => (hasFDerivAt_cayleyAngleChart x).hasFDerivWithinAt)
      injective_cayleyAngleChart.injOn, Measure.restrict_univ]
  apply lintegral_congr
  intro u
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← mul_assoc]
  congr 1
  unfold V W
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_det_cayleyChartDerivative,
    jacobiZ_reference_eq_cayleyHuaPickrellZ]
  congr 1
  rw [← mul_div_assoc, mul_comm ((∏ j, 2 / (1 + (u j) ^ 2)) : ℝ)]
  change _ = (jacobiWeight β δ (fun j => cayleyAngle (u j)) *
    (∏ j, 2 / (1 + (u j) ^ 2))) / _
  rw [jacobiWeight_cayleyAngle_mul_jacobian, mul_div_mul_left _ _
    (cayleyHuaPickrellFactor_pos β δ N).ne']

/-- The exact finite circular Jacobi law is obtained by converting a labelled
Hua–Pickrell row to its principal radian representatives. -/
theorem measurePreserving_principalCayleyAngles {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    MeasurePreserving (fun (u : Angles N) j => principalAngle (cayleyAngle (u j)))
      (cayleyHuaPickrellLaw β δ N) (jacobiLaw β δ N) := by
  have hRef := measurePreserving_principalJacobiLaw hβ hδ N
  exact hRef.comp ⟨measurable_cayleyAngleChart, map_cayleyAngleChart_eq_referenceJacobi hβ hδ N⟩

end SineBetaMom

end
