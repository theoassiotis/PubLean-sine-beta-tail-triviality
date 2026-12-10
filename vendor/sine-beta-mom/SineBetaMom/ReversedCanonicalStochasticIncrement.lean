module

public import SineBetaMom.ReversedCanonicalPhase
public import SineBetaMom.CanonicalPhaseAngleTime
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Interval Topology

namespace SineBetaMom

/-- Exact moving-frame increment. The canonical-vector increment is
multiplied by the frame at the right atom; this convention is essential
when the logarithmic time runs opposite to the original Brownian clock. -/
theorem reversedCanonicalStochasticFrame_increment (P : DiracPath)
    (H : ℝ → Fin 2 → ℝ) (s t : ℝ) :
    reversedCanonicalFrameVector P H t - reversedCanonicalFrameVector P H s =
      ((H t 0-H s 0) - P.x t*(H t 1-H s 1) - (P.x t-P.x s)*H s 1,
       P.y t*(H t 1-H s 1) + (P.y t-P.y s)*H s 1) := by
  apply Prod.ext <;> simp [reversedCanonicalFrameVector] <;> ring

/-- Transport a frozen canonical vector through a relative hyperbolic
step. Here `r=y(s)/y(t)` and `h=(x(s)-x(t))/y(t)`. -/
noncomputable def reversedCanonicalStochasticTransport (r h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+(h/r)*p.2,p.2/r)

/-- Exact pathwise transport plus the right-frame canonical increment.
No stochastic equation, asymptotic estimate or spectral restriction is used. -/
theorem reversedCanonicalStochasticFrame_eq_transport (P : DiracPath)
    (H : ℝ → Fin 2 → ℝ) (s t : ℝ) (hs : P.y s ≠ 0) (ht : P.y t ≠ 0) :
    reversedCanonicalFrameVector P H t =
      reversedCanonicalStochasticTransport (P.y s/P.y t) ((P.x s-P.x t)/P.y t)
        (reversedCanonicalFrameVector P H s) +
      ((H t 0-H s 0)-P.x t*(H t 1-H s 1), P.y t*(H t 1-H s 1)) := by
  apply Prod.ext <;> simp [reversedCanonicalFrameVector,reversedCanonicalStochasticTransport]
  all_goals field_simp [hs,ht] <;> ring

/-- The fixed signed coordinate swap turning the reversed original
Brownian increments into the source canonical noise convention. -/
def reversedCanonicalStochasticNoiseSwap (d : ℝ × ℝ) : ℝ × ℝ := (-d.2,-d.1)

/-- Frozen transport with an exponential height ratio. The horizontal
step is supplied in its exact right-atom normalization. -/
theorem reversedCanonicalStochasticTransport_exp (p : ℝ × ℝ) (c dt : ℝ)
    (d : ℝ × ℝ) (h : ℝ) :
    reversedCanonicalStochasticTransport (Real.exp (d.1+c*dt)) h p =
      (p.1+h*Real.exp (-d.1-c*dt)*p.2, Real.exp (-d.1-c*dt)*p.2) := by
  rw [reversedCanonicalStochasticTransport]
  have he : (Real.exp (d.1+c*dt))⁻¹ = Real.exp (-d.1-c*dt) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  apply Prod.ext <;> simp only [div_eq_mul_inv,he] <;> ring

/-- The first-order noise terms have exactly the source signs after the
fixed Brownian coordinate swap. -/
theorem reversedCanonicalStochasticNoiseSwap_coefficients (p d : ℝ × ℝ) :
    (reversedCanonicalStochasticNoiseSwap d).1 • canonicalPhaseReversedNoiseOne p +
      (reversedCanonicalStochasticNoiseSwap d).2 • canonicalPhaseReversedNoiseTwo p =
        (d.2*p.2,-d.1*p.2) := by
  apply Prod.ext <;>
    simp [reversedCanonicalStochasticNoiseSwap,canonicalPhaseReversedNoiseOne,
      canonicalPhaseReversedNoiseTwo]

end SineBetaMom

end
