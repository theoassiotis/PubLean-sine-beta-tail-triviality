/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MomentAssembly

/-! # Proposition 2.4: the rectangular constrained-pattern representation -/

@[expose] public section

open MeasureTheory

namespace CBetaE

/-- Proposition 2.4, with the same explicit Matsumoto hypothesis as
Proposition 2.8. The Fourier projection and all integral exchanges are proved. -/
theorem proposition_2_4 (N k q : ℕ) (_hN : 0 < N) (_hk : 0 < k) (_hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta)
    (hM : ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q beta hb t : ℂ) = jackMomentIntegrand N k q beta hb t) :
    cbetaMoment N k q beta hb =
      ∑ a : JPattern N k q, a.val.toGTPattern.weight (2 / beta) := by
  apply Complex.ofReal_injective
  calc
    (cbetaMoment N k q beta hb : ℂ) =
        ((∫ t : Fin k → Angle, mixedMoment (N := N) q beta hb t ∂torusMeasure k) : ℝ) :=
      congrArg Complex.ofReal (moment_eq_integral_mixedMoment N k q hb)
    _ = ∫ t : Fin k → Angle, (mixedMoment (N := N) q beta hb t : ℂ) ∂torusMeasure k :=
      integral_ofReal.symm
    _ = ∫ t, jackMomentIntegrand N k q beta hb t ∂torusMeasure k :=
      integral_congr_ae (Filter.Eventually.of_forall hM)
    _ = ∫ t, rectangularFourierSeries N k q (2 / beta) t ∂torusMeasure k :=
      integral_congr_ae (Filter.Eventually.of_forall (jackMomentIntegrand_eq_fourierSeries N k q hb))
    _ = ∑ a : JPattern N k q, (a.val.toGTPattern.weight (2 / beta) : ℂ) :=
      integral_rectangularFourierSeries N k q (2 / beta)
    _ = ((∑ a : JPattern N k q, a.val.toGTPattern.weight (2 / beta) : ℝ) : ℂ) :=
      (map_sum Complex.ofRealHom _ _).symm

end CBetaE

end
