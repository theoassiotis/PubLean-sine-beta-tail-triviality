module

public import SineBetaMom.ModifiedVerblunskyLaw
public import SineBetaMom.VerblunskyMixedExact
public import SineBetaMom.MorrisFromSzego
import Mathlib.Data.Fin.Rev

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace SineBetaMom

/-- Real symmetric-tilt factor from Li–Valkó's Θ(a+1,δ) laws. -/
noncomputable def jacobiCoefficientMass (a δ : ℝ) : ℝ :=
  Real.Gamma (1+a) * Real.Gamma (1+a+2*δ) / Real.Gamma (1+a+δ)^2

theorem jacobiCoefficientMass_pos {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    0 < jacobiCoefficientMass a δ := by
  unfold jacobiCoefficientMass
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))

private theorem coefficientGammaTransform_re_real_tilt (a δ : ℝ) :
    (coefficientGammaTransform (1+a) (2*δ) 0).re = jacobiCoefficientMass a δ := by
  unfold coefficientGammaTransform jacobiCoefficientMass
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
  rw [show ((2 * δ : ℝ) : ℂ) / 2 = (δ : ℂ) by push_cast; ring]
  simp only [← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    ← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Descending disk shape, equal to zero at the terminal unit coefficient. -/
noncomputable def finiteVerblunskyShape (β : ℝ) {n : ℕ} (j : Fin (n+1)) : ℝ :=
  β * ((n - j.val : ℕ) : ℝ) / 2

/-- The probability law Θ at a real nonnegative tilt, indexed in the order
of the monic recurrence. The shape-zero last coordinate uses unit Haar. -/
noncomputable def finiteJacobiCoefficientLaw (β δ : ℝ) {n : ℕ} (j : Fin (n + 1)) : Measure ℂ :=
  (finiteVerblunskyLaw β j).withDensity
    (fun z => ENNReal.ofReal (‖(1 : ℂ) - z‖^(2*δ) / jacobiCoefficientMass (finiteVerblunskyShape β j) δ))

private theorem ae_uniformUnitPoint_norm : ∀ᵐ z ∂uniformUnitPoint, ‖z‖ = 1 := by
  rw [uniformUnitPoint, ae_map_iff continuous_unitPoint.measurable.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Filter.Eventually.of_forall norm_unitPoint

theorem ae_finiteVerblunskyLaw_norm_le_one (β : ℝ) {n : ℕ} (j : Fin (n+1)) :
    ∀ᵐ z ∂finiteVerblunskyLaw β j, ‖z‖ ≤ 1 := by
  unfold finiteVerblunskyLaw
  split
  · exact (ae_verblunskyLaw_norm_lt_one _ _).mono (fun _ h => h.le)
  · exact ae_uniformUnitPoint_norm.mono (fun _ h => h.le)

private theorem norm_one_sub_rpow_integrable {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) {n : ℕ}
    (j : Fin (n+1)) :
    Integrable (fun z : ℂ => ‖(1 : ℂ)-z‖^(2*δ)) (finiteVerblunskyLaw β j) := by
  let := finiteVerblunskyLaw_isProbabilityMeasure hβ j
  have hM : Measurable (fun z : ℂ => ‖(1 : ℂ)-z‖^(2*δ)) := by fun_prop
  refine (integrable_const ((2 : ℝ) ^ (2*δ))).mono' ?_ ?_
  · exact hM.aestronglyMeasurable
  · filter_upwards [ae_finiteVerblunskyLaw_norm_le_one β j] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
    exact (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)

theorem integral_finiteVerblunskyLaw_norm_one_sub_rpow {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 ≤ δ) {n : ℕ} (j : Fin (n+1)) :
    (∫ z, ‖(1 : ℂ)-z‖^(2*δ) ∂finiteVerblunskyLaw β j) =
      jacobiCoefficientMass (finiteVerblunskyShape β j) δ := by
  by_cases hj : j.val < n
  · have hShape : finiteVerblunskyShape β j = β * (((n-1-j.val : ℕ) : ℝ) + 1) / 2 := by
      unfold finiteVerblunskyShape
      rw [← Nat.cast_succ, show (n-1-j.val).succ = n-j.val by omega]
    rw [finiteVerblunskyLaw, ite_eq_left hj,
      integral_verblunsky_norm_rpow_eq_of_mixedTransform verblunskyMixedTransform hβ _ (by positivity),
      coefficientGammaTransform_re_real_tilt, hShape]
  · have hShape : finiteVerblunskyShape β j = 0 := by
      unfold finiteVerblunskyShape
      simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j.val)]
    rw [finiteVerblunskyLaw, ite_eq_right hj, integral_uniformUnitPoint_norm_one_sub_rpow hδ, hShape]
    simp [jacobiCoefficientMass]

theorem finiteJacobiCoefficientLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {n : ℕ} (j : Fin (n+1)) :
    IsProbabilityMeasure (finiteJacobiCoefficientLaw β δ j) := by
  have hInt := (norm_one_sub_rpow_integrable hβ hδ j).div_const
    (jacobiCoefficientMass (finiteVerblunskyShape β j) δ)
  have hPos : 0 < jacobiCoefficientMass (finiteVerblunskyShape β j) δ :=
    jacobiCoefficientMass_pos (by unfold finiteVerblunskyShape; positivity) hδ
  have hNon : 0 ≤ᵐ[finiteVerblunskyLaw β j] (fun z : ℂ =>
      ‖(1 : ℂ)-z‖^(2*δ) / jacobiCoefficientMass (finiteVerblunskyShape β j) δ) :=
    Filter.Eventually.of_forall fun z => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hPos.le
  refine ⟨?_⟩
  rw [finiteJacobiCoefficientLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt hNon, integral_div,
    integral_finiteVerblunskyLaw_norm_one_sub_rpow hβ hδ,
    div_self hPos.ne', ENNReal.ofReal_one]

theorem prod_jacobiCoefficientMass_eq_morrisProduct (β δ : ℝ) (n : ℕ) :
    (∏ j : Fin (n+1), jacobiCoefficientMass (finiteVerblunskyShape β j) δ) =
      morrisProduct β δ (n+1) := by
  unfold morrisProduct
  rw [← Fin.prod_univ_eq_prod_range]
  let f (j : Fin (n+1)) := jacobiCoefficientMass (β * (j.val : ℝ) / 2) δ
  have hReverse : ∏ j, f ((@Fin.revPerm (n+1)) j) = ∏ j, f j :=
    Equiv.prod_comp (@Fin.revPerm (n+1)) f
  have hf (j : Fin (n+1)) : f ((@Fin.revPerm (n+1)) j) =
      jacobiCoefficientMass (finiteVerblunskyShape β j) δ := by
    unfold f finiteVerblunskyShape
    simp [Fin.val_rev]
  simp_rw [hf] at hReverse
  rw [hReverse]
  apply Finset.prod_congr rfl
  intro j _
  have hBase : β * (j.val : ℝ) / 2 = β / 2 * (j.val : ℝ) := by ring
  unfold f jacobiCoefficientMass
  rw [hBase]
  have hOrder : 1 + β / 2 * (j.val : ℝ) + 2 * δ = 1 + 2 * δ + β / 2 * (j.val : ℝ) := by ring
  have hShift : 1 + β / 2 * (j.val : ℝ) + δ = 1 + δ + β / 2 * (j.val : ℝ) := by ring
  rw [hOrder, hShift]

/-- The exact tilt of the independent row has a product form. -/
theorem pi_finiteJacobiCoefficientLaw_eq_withDensity {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (n : ℕ) :
    (Measure.pi fun j : Fin (n+1) => finiteJacobiCoefficientLaw β δ j) =
      (Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j).withDensity
        (fun γ => ENNReal.ofReal ((∏ j, ‖(1 : ℂ) - γ j‖^(2*δ)) / morrisProduct β δ (n+1))) := by
  let (j : Fin (n+1)) := finiteVerblunskyLaw_isProbabilityMeasure hβ j
  unfold finiteJacobiCoefficientLaw
  rw [pi_withDensity_ofReal (hf := fun j => (norm_one_sub_rpow_integrable hβ hδ j).div_const _)]
  · congr 1
    funext γ
    rw [Finset.prod_div_distrib, prod_jacobiCoefficientMass_eq_morrisProduct]
  · intro j
    refine Filter.Eventually.of_forall fun z => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    exact (jacobiCoefficientMass_pos (by unfold finiteVerblunskyShape; positivity) hδ).le

end SineBetaMom

end
