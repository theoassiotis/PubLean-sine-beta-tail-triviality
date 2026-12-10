/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularEnsemble

/-!
# Fubini reduction of moments to mixed characteristic-polynomial averages

All integrability obligations are discharged using continuity on compact tori.
No Jack-polynomial averaging identity is assumed in this result.
-/

@[expose] public section

namespace CBetaE

open MeasureTheory

theorem continuous_jointMoment {N k q : ℕ} {beta : ℝ} (hb : 0 < beta) :
    Continuous (fun p : (Fin N → Angle) × (Fin k → Angle) =>
      cbetaDensity beta hb p.1 *
        ∏ j, ‖characteristicPolynomial p.1 (p.2 j)‖ ^ (2 * q)) := by
  apply Continuous.mul ((continuous_cbetaDensity hb).comp continuous_fst)
  apply continuous_finsetProd
  intro j _
  exact (continuous_characteristicPolynomial.comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))).norm.pow _

theorem integrable_jointMoment {N k q : ℕ} {beta : ℝ} (hb : 0 < beta) :
    Integrable (fun p : (Fin N → Angle) × (Fin k → Angle) =>
      cbetaDensity beta hb p.1 *
        ∏ j, ‖characteristicPolynomial p.1 (p.2 j)‖ ^ (2 * q))
      ((torusMeasure N).prod (torusMeasure k)) :=
  (continuous_jointMoment hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The first displayed equality in the proof of Proposition 2.4. -/
theorem moment_eq_integral_mixedMoment (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb =
      ∫ t : Fin k → Angle, mixedMoment (N := N) q beta hb t ∂torusMeasure k := by
  unfold cbetaMoment
  calc
    (∫ theta, cbetaDensity beta hb theta * partitionFunction theta q ^ k ∂torusMeasure N) =
        ∫ theta, ∫ t : Fin k → Angle, cbetaDensity beta hb theta *
          ∏ j, ‖characteristicPolynomial theta (t j)‖ ^ (2 * q)
            ∂torusMeasure k ∂torusMeasure N := by
      apply integral_congr_ae
      filter_upwards with theta
      rw [integral_const_mul]
      unfold torusMeasure partitionFunction
      rw [integral_fintype_prod_eq_pow (ι := Fin k) (μ := angleMeasure)
        (fun t : Angle => ‖characteristicPolynomial theta t‖ ^ (2 * q)), Fintype.card_fin]
    _ = ∫ t : Fin k → Angle, ∫ theta, cbetaDensity beta hb theta *
          ∏ j, ‖characteristicPolynomial theta (t j)‖ ^ (2 * q)
            ∂torusMeasure N ∂torusMeasure k :=
      integral_integral_swap (integrable_jointMoment hb)
    _ = _ := rfl

end CBetaE

end
