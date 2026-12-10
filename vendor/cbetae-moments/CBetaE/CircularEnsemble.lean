/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Torus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The CbetaE density and moments

These are the literal integrals in equations (1)--(4), in angular coordinates
measured in turns and with product Haar measure of mass one. The Gamma factor
is the printed one. Normalisation of the density is a theorem obligation, not
an axiom and not an assumption in these definitions.
-/

@[expose] public section

namespace CBetaE

open MeasureTheory

/-- The density's Gamma factor relative to normalised angular Haar measure. -/
noncomputable def cbetaNormalization (N : ℕ) (beta : ℝ) : ℝ :=
  Real.Gamma (1 + beta / 2) ^ N / Real.Gamma (1 + N * beta / 2)

/-- The CbetaE density, equation (1), on its positive-beta domain. -/
noncomputable def cbetaDensity {N : ℕ} (beta : ℝ) (_hb : 0 < beta)
    (theta : Fin N → Angle) : ℝ :=
  cbetaNormalization N beta * ∏ i : Fin N, ∏ j : Fin N,
    if i < j then ‖unitPoint (theta i) - unitPoint (theta j)‖ ^ beta else 1

/-- The characteristic polynomial in equation (2), on the circle. -/
noncomputable def characteristicPolynomial {N : ℕ} (theta : Fin N → Angle) (t : Angle) : ℂ :=
  ∏ j, (1 - star (unitPoint t) * unitPoint (theta j))

/-- The partition function in equation (3). -/
noncomputable def partitionFunction {N : ℕ} (theta : Fin N → Angle) (q : ℕ) : ℝ :=
  ∫ t, ‖characteristicPolynomial theta t‖ ^ (2 * q) ∂angleMeasure

/-- The actual density-weighted moment in equation (4). -/
noncomputable def cbetaMoment (N k q : ℕ) (beta : ℝ) (hb : 0 < beta) : ℝ :=
  ∫ theta, cbetaDensity beta hb theta * partitionFunction theta q ^ k ∂torusMeasure N

/-- The mixed characteristic-polynomial expectation used in Proposition 2.3. -/
noncomputable def mixedMoment {N k : ℕ} (q : ℕ) (beta : ℝ) (hb : 0 < beta)
    (t : Fin k → Angle) : ℝ :=
  ∫ theta, cbetaDensity beta hb theta *
    ∏ j, ‖characteristicPolynomial theta (t j)‖ ^ (2 * q) ∂torusMeasure N

theorem cbetaNormalization_pos (N : ℕ) {beta : ℝ} (hb : 0 < beta) :
    0 < cbetaNormalization N beta := by
  apply div_pos
  · exact pow_pos (Real.Gamma_pos_of_pos (by positivity)) _
  · exact Real.Gamma_pos_of_pos (by positivity)

theorem continuous_cbetaDensity {N : ℕ} {beta : ℝ} (hb : 0 < beta) :
    Continuous (cbetaDensity (N := N) beta hb) := by
  unfold cbetaDensity
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  split_ifs
  · apply Continuous.rpow_const
    · exact ((continuous_unitPoint.comp (continuous_apply i)).sub
        (continuous_unitPoint.comp (continuous_apply j))).norm
    · intro theta; exact Or.inr hb.le
  · exact continuous_const

theorem cbetaDensity_nonneg {N : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin N → Angle) : 0 ≤ cbetaDensity beta hb theta := by
  apply mul_nonneg (cbetaNormalization_pos N hb).le
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact zero_le_one

theorem continuous_characteristicPolynomial {N : ℕ} :
    Continuous (fun p : (Fin N → Angle) × Angle => characteristicPolynomial p.1 p.2) := by
  unfold characteristicPolynomial
  apply continuous_finsetProd
  intro j _
  exact continuous_const.sub ((continuous_unitPoint.comp continuous_snd).star.mul
    (continuous_unitPoint.comp ((continuous_apply j).comp continuous_fst)))

theorem continuous_partitionFunction {N : ℕ} (q : ℕ) :
    Continuous (fun theta : Fin N → Angle => partitionFunction theta q) := by
  unfold partitionFunction
  have hc : Continuous (fun p : (Fin N → Angle) × Angle =>
      ‖characteristicPolynomial p.1 p.2‖ ^ (2 * q)) :=
    continuous_characteristicPolynomial.norm.pow _
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := angleMeasure) hc isCompact_univ)

theorem integrable_cbetaMoment (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) :
    Integrable (fun theta : Fin N → Angle =>
      cbetaDensity beta hb theta * partitionFunction theta q ^ k) (torusMeasure N) := by
  exact ((continuous_cbetaDensity hb).mul ((continuous_partitionFunction q).pow k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end CBetaE

end
