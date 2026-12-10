/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordProducts
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Periodic integration by parts with the actual chord-product weight -/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace CBetaE

theorem intervalIntegrable_complex_circleChordProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (a b : ℝ) :
    IntervalIntegrable (fun t => (circleChordProductDerivative s delta z t : ℂ)) volume a b := by
  have hi := intervalIntegrable_circleChordProductDerivative s hd z a b
  exact ⟨hi.1.ofReal, hi.2.ofReal⟩

/-- All collision and integrability obligations for the weight are discharged;
the test function is continuously differentiable and periodic at the endpoints. -/
theorem integral_circleChordProduct_parts {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle)
    (g g' : ℝ → ℂ) (a : ℝ) (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hperiod : g (a + 1) = g a) :
    (∫ t in a..a + 1, (circleChordProductDerivative s delta z t : ℂ) * g t) =
      -(∫ t in a..a + 1, (circleChordProduct s delta z t : ℂ) * g' t) := by
  have hw : Continuous (fun t => (circleChordProduct s delta z t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_circleChordProduct s hd z)
  apply intervalIntegral_parts_off_finset (circleChordCollisionSet s z a)
    (fun t => (circleChordProduct s delta z t : ℂ))
    (fun t => (circleChordProductDerivative s delta z t : ℂ)) g g' a (a + 1)
    (by linarith) hw.continuousOn hg.continuousOn
  · intro t ht hex
    exact (hasDerivAt_circleChordProduct s delta z t
      (circleChordProduct_no_collision s z a t ht hex)).ofReal_comp
  · exact fun t _ _ => hderiv t
  · exact (intervalIntegrable_complex_circleChordProductDerivative s hd z a (a + 1)).mul_continuousOn
      hg.continuousOn
  · exact (hw.mul hg').intervalIntegrable a (a + 1)
  · rw [circleChordProduct_periodic s delta z a, hperiod]

end CBetaE

end
