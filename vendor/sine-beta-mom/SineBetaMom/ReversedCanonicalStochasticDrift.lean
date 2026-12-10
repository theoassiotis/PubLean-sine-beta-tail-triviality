module

public import SineBetaMom.ReversedCanonicalStochasticCompact
public import SineBetaMom.DiracCanonicalAffine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Interval Topology

namespace SineBetaMom

/-- The canonical finite-variation term in the moving frame is a rotation
with angular speed exactly the spectral parameter. -/
theorem reversedCanonicalStochasticFrame_canonicalRHS {P : DiracPath} {t : ℝ}
    (ht : 0 < P.y t) (z : ℝ) (H : ℝ → Fin 2 → ℝ) :
    ((diracCanonicalRHS P z t (H t)) 0-P.x t*(diracCanonicalRHS P z t (H t)) 1,
      P.y t*(diracCanonicalRHS P z t (H t)) 1) =
      ((z/2)*(reversedCanonicalFrameVector P H t).2,
        -(z/2)*(reversedCanonicalFrameVector P H t).1) := by
  rw [diracCanonicalRHS_eq_components ht]
  apply Prod.ext <;> simp only [reversedCanonicalFrameVector,Matrix.cons_val_zero,Matrix.cons_val_one]
  all_goals field_simp [ht.ne'] <;> ring

/-- Exact finite canonical increments follow from the existing absolutely
continuous solution and its almost-everywhere real ODE. -/
theorem reversedCanonicalStochastic_integral_canonicalRHS {P : DiracPath} {s t z : ℝ}
    {H : ℝ → Fin 2 → ℝ} (hAC : AbsolutelyContinuousOnInterval H s t)
    (hD : ∀ᵐ u ∂volume, u ∈ uIoc s t → HasDerivAt H (diracCanonicalRHS P z u (H u)) u)
    (i : Fin 2) :
    (∫ u in s..t, (diracCanonicalRHS P z u (H u)) i) = H t i-H s i := by
  have hACi : AbsolutelyContinuousOnInterval (fun u => H u i) s t :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hAC
  calc
    _ = ∫ u in s..t, deriv (fun u => H u i) u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hD] with u hu hU
      exact ((hasDerivAt_pi.mp (hu hU)) i).deriv.symm
    _ = _ := hACi.integral_deriv_eq_sub

/-- The exact right-atom moving-frame increment with its canonical
finite-variation contribution written as actual Lebesgue integrals. -/
theorem reversedCanonicalStochasticFrame_eq_transport_add_integral
    {P : DiracPath} {H : ℝ → Fin 2 → ℝ} {s t z : ℝ}
    (hs : P.y s ≠ 0) (ht : P.y t ≠ 0)
    (hAC : AbsolutelyContinuousOnInterval H s t)
    (hD : ∀ᵐ u ∂volume, u ∈ uIoc s t → HasDerivAt H (diracCanonicalRHS P z u (H u)) u) :
    reversedCanonicalFrameVector P H t =
      reversedCanonicalStochasticTransport (P.y s/P.y t) ((P.x s-P.x t)/P.y t)
        (reversedCanonicalFrameVector P H s) +
      ((∫ u in s..t, (diracCanonicalRHS P z u (H u)) 0)-
        P.x t*(∫ u in s..t, (diracCanonicalRHS P z u (H u)) 1),
        P.y t*(∫ u in s..t, (diracCanonicalRHS P z u (H u)) 1)) := by
  rw [reversedCanonicalStochastic_integral_canonicalRHS hAC hD 0,
    reversedCanonicalStochastic_integral_canonicalRHS hAC hD 1]
  exact reversedCanonicalStochasticFrame_eq_transport P H s t hs ht

/-- Multiplying physical time by ds/du=β exp(βu/4)/4 gives exactly
the finite-variation part of the source canonical logarithmic-time equation. -/
theorem reversedCanonicalStochasticFrame_log_drift (β z u : ℝ) (p : ℝ × ℝ) :
    ((β/4*Real.exp (β*u/4)) * ((z/2)*p.2),
      (β/4*Real.exp (β*u/4)) * (-(z/2)*p.1)) =
      canonicalPhaseReversedDrift β 0 z u p := by
  apply Prod.ext <;> simp [canonicalPhaseReversedDrift] <;> ring

end SineBetaMom

end
