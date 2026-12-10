/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackAngles
public import CBetaE.MomentFubini

/-!
# Conditional assembly of Proposition 2.8

The sole hypothesis below is the precise mixed CbetaE/Jack identity of
Proposition 2.3. This assembly assumes that identity explicitly; it is a
conditional theorem, not a proof of the unconditional Proposition 2.8.
All finite sums, integrability, Fubini, angular projection and weight transport
are proved here or in imported checked modules.
-/

@[expose] public section

namespace CBetaE

open MeasureTheory

/-- The integral of the actual Jack expression equals the source's paired-array sum. -/
theorem integral_jackMomentIntegrand (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) :
    (∫ t, jackMomentIntegrand N k q beta hb t ∂torusMeasure k) =
      ∑ b : IPattern N k q, (b.val.weight (2 / beta) : ℂ) := by
  have he : (fun t => jackMomentIntegrand N k q beta hb t) =
      rectangularFourierSeries N k q (2 / beta) :=
    funext (jackMomentIntegrand_eq_fourierSeries N k q hb)
  rw [he]
  exact integral_rectangularFourierSeries_eq_paired N k q (div_pos (by norm_num) hb)

/-- Internal conditional assembly: the only unproved input is Proposition 2.3 itself. -/
theorem moment_eq_paired_of_matsumoto (N k q : ℕ) {beta : ℝ} (hb : 0 < beta)
    (hM : ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q beta hb t : ℂ) = jackMomentIntegrand N k q beta hb t) :
    cbetaMoment N k q beta hb = ∑ b : IPattern N k q, b.val.weight (2 / beta) := by
  apply Complex.ofReal_injective
  calc
    (cbetaMoment N k q beta hb : ℂ) =
        ((∫ t : Fin k → Angle, mixedMoment (N := N) q beta hb t ∂torusMeasure k) : ℝ) :=
      congrArg Complex.ofReal (moment_eq_integral_mixedMoment N k q hb)
    _ = ∫ t : Fin k → Angle, (mixedMoment (N := N) q beta hb t : ℂ) ∂torusMeasure k :=
      integral_ofReal.symm
    _ = ∫ t, jackMomentIntegrand N k q beta hb t ∂torusMeasure k :=
      integral_congr_ae (Filter.Eventually.of_forall hM)
    _ = ∑ b : IPattern N k q, (b.val.weight (2 / beta) : ℂ) :=
      integral_jackMomentIntegrand N k q hb
    _ = ((∑ b : IPattern N k q, b.val.weight (2 / beta) : ℝ) : ℂ) :=
      (map_sum Complex.ofRealHom _ _).symm

end CBetaE

end
