module

public import SineBetaMom.ReversedCanonicalStochasticDrift

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- The second-order centered remainder of the exact geometric height
increment. At δ=0 this is the ordinary exponential martingale remainder. -/
noncomputable def reversedCanonicalStochasticHeightRemainder (δ h b : ℝ) : ℝ :=
  Real.exp (b-(δ+1/2)*h)-1-b+δ*h-(1/2:ℝ)*(b^2-h)

/-- A concrete cubic exponential remainder, from Mathlib's power series
bound. A constant one suffices on the unit neighborhood of zero. -/
theorem reversedCanonicalStochastic_exp_remainder {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x-1-x-x^2/2| ≤ |x|^3 := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  have hExpr : Real.exp x-1-x-x^2/2 = Real.exp x-(1+x+x^2/2) := by ring
  rw [hExpr]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg x) 3])

/-- The exact height Taylor remainder separates the absolute cubic
Brownian term from the time/noise and squared-time errors. -/
theorem reversedCanonicalStochasticHeightRemainder_bound (δ h b : ℝ)
    (hSmall : |b-(δ+1/2)*h| ≤ 1) :
    |reversedCanonicalStochasticHeightRemainder δ h b| ≤
      |b-(δ+1/2)*h|^3 + |δ+1/2| * |b| * |h| + ((δ+1/2)^2/2)*h^2 := by
  let c := δ+1/2
  let R := Real.exp (b-c*h)-1-(b-c*h)-(b-c*h)^2/2
  have hR : |R| ≤ |b-c*h|^3 := reversedCanonicalStochastic_exp_remainder hSmall
  have hEq : reversedCanonicalStochasticHeightRemainder δ h b = R+(-c*b*h)+(c^2/2)*h^2 := by
    dsimp [R,c,reversedCanonicalStochasticHeightRemainder]
    ring
  rw [hEq]
  have h₁ := abs_add_le (R+(-c*b*h)) ((c^2/2)*h^2)
  have h₂ := abs_add_le R (-c*b*h)
  rw [abs_mul,abs_mul,abs_neg] at h₂
  rw [abs_of_nonneg (by positivity : 0 ≤ (c^2/2)*h^2)] at h₁
  change _ ≤ |b-c*h|^3+|c| * |b| * |h|+(c^2/2)*h^2
  linarith

/-- Exact one-step decomposition into source drift, the two canonical
noises, centered quadratic height, horizontal error and finite-variation
error. Only the exact geometric height factor is used here. -/
theorem reversedCanonicalStochastic_step_expansion (β δ spectral u h : ℝ)
    (p w f : ℝ × ℝ) (e : ℝ) :
    ((p.1-(w.1+e)*p.2,Real.exp (w.2-(δ+1/2)*h)*p.2)+f)-p =
      h • canonicalPhaseReversedDrift β δ spectral u p +
      (w.1 • canonicalPhaseReversedNoiseOne p + w.2 • canonicalPhaseReversedNoiseTwo p) +
      (0,(1/2:ℝ)*p.2*(w.2^2-h)) +
      ((-e*p.2,reversedCanonicalStochasticHeightRemainder δ h w.2*p.2)+
        (f-h • canonicalPhaseReversedDrift β 0 spectral u p)) := by
  apply Prod.ext <;>
    simp [canonicalPhaseReversedDrift,canonicalPhaseReversedNoiseOne,
      canonicalPhaseReversedNoiseTwo,reversedCanonicalStochasticHeightRemainder] <;> ring

end SineBetaMom

end
