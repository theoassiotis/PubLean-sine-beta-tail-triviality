module

public import CollisionNoncollision.EquilibriumResolvent
public import CollisionNoncollision.Diffusion

                                                                        
                                                                        
                                                                   

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- The supplied diffusion's actual Laplace response inherits the unit
equilibrium bound from the exact closed-form resolvent, almost everywhere. -/
theorem equilibrium_laplace_response_le {μ : Law} (hclos : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} {e : Configuration → ℝ}
    (hem : Measurable e) (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      a * (∫ t in Ici (0 : ℝ), Real.exp (-(a + 1) * t) *
        transition X.laws t.toNNReal e θ) ≤ e θ := by
  have heLp := he.choose_spec.1
  let u := fun θ => ∫ t in Ici (0 : ℝ), Real.exp (-(a + 1) * t) *
    transition X.laws t.toNNReal e θ
  have hReal := X.realizesForm (a + 1) (add_pos ha zero_lt_one) e hem heLp
  change ClosedDomain μ u ∧
    (∀ v, ClosedDomain μ v → energyBilinear μ u v +
      (a + 1) * (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) =
      ∫ θ, e θ * v θ ∂(μ : Measure Configuration)) at hReal
  have huLp := hReal.1.choose_spec.1
  have hclass := toLp_eq_formResolvent_of_variational hclos (add_pos ha zero_lt_one)
    heLp huLp hReal.1 hReal.2
  have hrep : (formResolvent μ (add_pos ha zero_lt_one) (heLp.toLp e) : Configuration → ℝ) =ᵐ[
      (μ : Measure Configuration)] u := by
    rw [← hclass]
    exact huLp.coeFn_toLp
  have hbound := equilibrium_normalized_formResolvent_le hclos he hea hemin he01 ha
  filter_upwards [hbound, Lp.coeFn_smul a (formResolvent μ (add_pos ha zero_lt_one) (heLp.toLp e)), hrep]
    with θ hθ hθsmul hθrep
  rw [hθsmul, Pi.smul_apply, smul_eq_mul, hθrep] at hθ
  exact hθ

/-- A single reference-law conull set supports all positive integer-rate
Laplace inequalities simultaneously. -/
theorem equilibrium_integerRate_laplace_response_le {μ : Law} (hclos : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} {e : Configuration → ℝ}
    (hem : Measurable e) (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ n : ℕ,
      ((n : ℝ) + 1) * (∫ t in Ici (0 : ℝ), Real.exp (-((n : ℝ) + 2) * t) *
        transition X.laws t.toNNReal e θ) ≤ e θ := by
  apply ae_all_iff.mpr
  intro n
  have hh := equilibrium_laplace_response_le hclos X hem he hea hemin he01
    (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  simpa only [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using hh

end
end CollisionNoncollision
