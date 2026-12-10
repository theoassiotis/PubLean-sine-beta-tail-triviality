module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

/-- Conditional Cauchy–Schwarz. The simultaneous rational inequalities for
the square of `q*f-g` extend by density to all real `q`. -/
theorem condExp_mul_le_sqrt_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun ω => (f ω)^2) P) (hg : Integrable (fun ω => (g ω)^2) P)
    (hfg : Integrable (f*g) P) :
    P[f*g | m] ≤ᵐ[P] fun ω => Real.sqrt (P[(fun ω => (f ω)^2) | m] ω) *
      Real.sqrt (P[(fun ω => (g ω)^2) | m] ω) := by
  let F (ω : Ω) := (f ω)^2
  let G (ω : Ω) := (g ω)^2
  let H := f*g
  let A := P[F | m]
  let B := P[G | m]
  let C := P[H | m]
  have hAB : 0 ≤ᵐ[P] A := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg (f ω))
  have hBB : 0 ≤ᵐ[P] B := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg (g ω))
  have hRat (q : ℚ) : ∀ᵐ ω ∂P,
      0 ≤ A ω * ((q : ℝ)*(q : ℝ)) + (-2*C ω) * (q : ℝ) + B ω := by
    let a : ℝ := (q : ℝ)^2
    let b : ℝ := -2*(q : ℝ)
    have ha : Integrable (a • F) P := hf.smul a
    have hb : Integrable (b • H) P := hfg.smul b
    have hNonneg : 0 ≤ᵐ[P] (a • F + b • H) + G := ae_of_all _ fun ω => by
      change 0 ≤ a * (f ω)^2 + b * (f ω * g ω) + (g ω)^2
      dsimp [a, b]
      nlinarith only [sq_nonneg ((q : ℝ)*f ω - g ω)]
    have h0 := condExp_nonneg (m := m) hNonneg
    have h1 := condExp_add (ha.add hb) hg m
    have h2 := condExp_add ha hb m
    have h3 := condExp_smul (μ := P) a F m
    have h4 := condExp_smul (μ := P) b H m
    filter_upwards [h0,h1,h2,h3,h4] with ω h0 h1 h2 h3 h4
    rw [h1] at h0
    change 0 ≤ P[a • F + b • H | m] ω + B ω at h0
    rw [h2] at h0
    change 0 ≤ P[a • F | m] ω + P[b • H | m] ω + B ω at h0
    rw [h3, h4] at h0
    change 0 ≤ a * A ω + b * C ω + B ω at h0
    dsimp [a,b] at h0
    nlinarith only [h0]
  filter_upwards [ae_all_iff.mpr hRat, hAB, hBB] with ω hRat hA hB
  have hPoly : ∀ u : ℝ, 0 ≤ A ω * (u*u) + (-2*C ω)*u + B ω := by
    refine isClosed_property Rat.denseRange_cast (p := fun u : ℝ =>
      0 ≤ A ω * (u*u) + (-2*C ω)*u + B ω) ?_ hRat
    exact isClosed_le continuous_const (by fun_prop)
  have hD := discrim_le_zero hPoly
  have hSq : (C ω)^2 ≤ A ω * B ω := by
    unfold discrim at hD
    nlinarith only [hD]
  change C ω ≤ Real.sqrt (A ω) * Real.sqrt (B ω)
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hSq)

end SineBetaMom

end
