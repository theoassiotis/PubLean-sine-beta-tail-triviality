module

public import SineBetaMom.MomentIdentity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The product at fixed angles with the exponents applied directly to the
norms of the characteristic polynomials. -/
noncomputable def angleJointPower {N ℓ : ℕ} (r x : Fin ℓ → ℝ) (θ : Angles N) : ℝ :=
  ∏ j, ‖characteristic θ (unitPoint (x j))‖ ^ (r j)

noncomputable def circularJointMoment {ℓ : ℕ} (β : ℝ) (N : ℕ)
    (r x : Fin ℓ → ℝ) : ℝ :=
  ∫ θ, angleJointPower r x θ ∂circularLaw β N

theorem angleJointPower_nonneg {N ℓ : ℕ} (r x : Fin ℓ → ℝ) (θ : Angles N) :
    0 ≤ angleJointPower r x θ :=
  Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

theorem continuous_angleJointPower {ℓ : ℕ} (N : ℕ) {r : Fin ℓ → ℝ}
    (hr : ∀ j, 0 ≤ r j) (x : Fin ℓ → ℝ) :
    Continuous (angleJointPower (N := N) r x) := by
  apply continuous_finsetProd
  intro j _
  exact ((continuous_characteristic N).comp
    (continuous_id.prodMk continuous_const)).norm.rpow_const (fun _ => Or.inr (hr j))

theorem angleJointPower_cons {N ℓ : ℕ} (a y : ℝ)
    (r x : Fin ℓ → ℝ) (θ : Angles N) :
    angleJointPower (Fin.cons a r) (Fin.cons y x) θ =
      ‖characteristic θ (unitPoint y)‖ ^ a * angleJointPower r x θ := by
  unfold angleJointPower
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem scaledQ_eq_q_unitPoint {N : ℕ} (θ : Angles N) (x : ℝ) :
    scaledQ θ (x : ℂ) = q θ (unitPoint (x / (N : ℝ))) := by
  simp only [scaledQ, unitPoint, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc]

private theorem measurable_q_const {N : ℕ} (z : ℂ) :
    Measurable (fun θ : Angles N => q θ z) := by
  unfold q
  apply Finset.measurable_prod
  intro i _
  fun_prop

private theorem jacobiWeight_mul_scaledQ {N ℓ : ℕ} (β δ : ℝ) (r x : Fin ℓ → ℝ)
    {θ : Angles N} (hθ : characteristic θ 1 ≠ 0) :
    jacobiWeight β δ θ * (∏ j, ‖scaledQ θ (x j : ℂ)‖ ^ (r j)) =
      circularWeight β θ *
        angleJointPower (Fin.cons (2 * δ - ∑ j, r j) r)
          (Fin.cons 0 (fun j => x j / (N : ℝ))) θ := by
  have hA : 0 < ‖characteristic θ 1‖ := norm_pos_iff.mpr hθ
  simp_rw [scaledQ_eq_q_unitPoint, q_eq_characteristic_div hθ, norm_div,
    Real.div_rpow (norm_nonneg _) hA.le, Finset.prod_div_distrib,
    ← Real.rpow_sum_of_pos hA]
  rw [jacobiWeight, angleJointPower_cons, unitPoint_zero, angleJointPower,
    Real.rpow_sub hA]
  have hAn : ‖characteristic θ 1‖ ^ (∑ j, r j) ≠ 0 :=
    (Real.rpow_pos_of_pos hA _).ne'
  field_simp [hAn]

/-- The final change of measure in §3. The zero of the anchor polynomial is
removed almost surely before taking the power ratios. -/
theorem multipointMoment_eq_ofReal_circularJointMoment_div {ℓ : ℕ}
    (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) (r x : Fin ℓ → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hrsum : (∑ j, r j) ≤ 2 * δ) :
    multipointMoment β δ N r x =
      ENNReal.ofReal
        (circularJointMoment β N (Fin.cons (2 * δ - ∑ j, r j) r)
          (Fin.cons 0 (fun j => x j / (N : ℝ))) / onePointMoment β δ N) := by
  let Q (θ : Angles N) : ℝ := ∏ j, ‖scaledQ θ (x j : ℂ)‖ ^ (r j)
  let A := angleJointPower (N := N) (Fin.cons (2 * δ - ∑ j, r j) r)
    (Fin.cons 0 (fun j => x j / (N : ℝ)))
  have hQ : Measurable Q := by
    apply Finset.measurable_prod
    intro j _
    have hc : Continuous (fun y : ℝ => y ^ (r j)) :=
      continuous_id.rpow_const (fun _ => Or.inr (hr j))
    exact hc.measurable.comp (measurable_q_const _).norm
  have hAm : Continuous A :=
    continuous_angleJointPower N (Fin.cases (sub_nonneg.mpr hrsum) hr) _
  have hAn (θ : Angles N) : 0 ≤ A θ := angleJointPower_nonneg _ _ θ
  have hW := (continuous_jacobiWeight hβ hδ N).measurable
  have hZ := jacobiZ_pos hβ hδ N
  have hC := circularZ_pos hβ N
  change (∫⁻ θ, ENNReal.ofReal (Q θ) ∂jacobiLaw β δ N) = _
  unfold jacobiLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW.div_const _).ennreal_ofReal hQ.ennreal_ofReal]
  have hI0 : Integrable (fun θ => circularWeight β θ * A θ) (anglesVolume N) :=
    integrable_anglesVolume_of_continuous ((continuous_circularWeight hβ N).mul hAm)
  have hI : Integrable (fun θ => (circularWeight β θ * A θ) / jacobiZ β δ N)
      (anglesVolume N) := hI0.div_const _
  have hE :
      (∫⁻ θ, (ENNReal.ofReal (jacobiWeight β δ θ / jacobiZ β δ N) *
        ENNReal.ofReal (Q θ)) ∂anglesVolume N) =
      ∫⁻ θ, ENNReal.ofReal ((circularWeight β θ * A θ) / jacobiZ β δ N) ∂anglesVolume N := by
    apply lintegral_congr_ae
    filter_upwards [characteristic_one_ne_zero_ae N] with θ hθ
    rw [← ENNReal.ofReal_mul (div_nonneg (jacobiWeight_nonneg β δ θ) hZ.le),
      div_mul_eq_mul_div, jacobiWeight_mul_scaledQ β δ r x hθ]
  rw [Pi.mul_def, hE, ← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall (fun θ => div_nonneg (mul_nonneg (circularWeight_nonneg β θ) (hAn θ))
      hZ.le)), integral_div, onePointMoment_eq_normalizerRatio hβ]
  unfold circularJointMoment
  rw [integral_circularLaw hβ]
  congr 1
  field_simp [hC.ne', hZ.ne']
  rfl

end SineBetaMom

end
