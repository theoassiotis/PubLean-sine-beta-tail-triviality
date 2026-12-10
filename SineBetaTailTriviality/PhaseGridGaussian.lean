module

public import SineBetaTailTriviality.PhaseCharacteristic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaMom

/-- A deterministic planar linear form in the successive original driver increments. -/
noncomputable def brownianGridLinearForm (P : PhaseModel) (τ : ℕ → ℝ)
    (u : ℕ → ℝ × ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range n, ((u i).1*(noiseIncrement P (τ i) (τ (i+1)) ω).1 +
    (u i).2*(noiseIncrement P (τ i) (τ (i+1)) ω).2)

/-- The exact variance of a weighted Brownian grid linear form. -/
def brownianGridVariance (τ : ℕ → ℝ) (u : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (τ (i+1)-τ i)*((u i).1^2+(u i).2^2)

theorem brownianGridVariance_nonneg (τ : ℕ → ℝ) (hτ : Monotone τ)
    (u : ℕ → ℝ × ℝ) (n : ℕ) : 0 ≤ brownianGridVariance τ u n := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (sub_nonneg.mpr (hτ (Nat.le_succ i))) (by positivity)

/-- The exact finite-grid Gaussian characteristic, retaining any bounded mark
measurable before the first grid time. -/
theorem integral_marked_phaseUnit_brownianGridLinearForm_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (u : ℕ → ℝ × ℝ) (n : ℕ)
    (Z : P.Sample → ℂ) (hZ : @Measurable _ _ (noisePast P (τ 0)) _ Z)
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1) :
    (∫ ω, Z ω * phaseUnit (brownianGridLinearForm P τ u n ω) ∂P.law) =
      (Real.exp (-brownianGridVariance τ u n/2) : ℂ) * ∫ ω, Z ω ∂P.law := by
  let A : ℕ → P.Sample → ℝ × ℝ := fun i _ => u i
  have hV (ω : P.Sample) :
      phaseMeshBracket (fun i => Real.toNNReal (τ (i+1)-τ i)) A n ω =
        brownianGridVariance τ u n := by
    unfold phaseMeshBracket brownianGridVariance
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hτ (Nat.le_succ i)))]
  have hComp := phase_noise_mesh_compensated_identity_of_bound hN τ hτ Z A
    (fun i => ‖u i‖) hZ (fun _ => measurable_const) hZb
    (fun i => Eventually.of_forall fun _ => le_refl ‖u i‖) n
  simp_rw [hV] at hComp
  simp only [phaseCompensated] at hComp
  change (∫ ω, Z ω * (phaseUnit (brownianGridLinearForm P τ u n ω) *
      (Real.exp (brownianGridVariance τ u n/2) : ℂ)) ∂P.law) = ∫ ω, Z ω ∂P.law at hComp
  simp_rw [← mul_assoc] at hComp
  rw [integral_mul_const] at hComp
  have hCancel : (Real.exp (brownianGridVariance τ u n/2) : ℂ) *
      (Real.exp (-brownianGridVariance τ u n/2) : ℂ) = 1 := by
    have hh : Real.exp (brownianGridVariance τ u n/2) *
        Real.exp (-brownianGridVariance τ u n/2) = 1 := by
      rw [← Real.exp_add]
      rw [show brownianGridVariance τ u n/2 + -brownianGridVariance τ u n/2 = 0 by ring]
      exact Real.exp_zero
    exact_mod_cast hh
  calc
    _ = (∫ ω, Z ω * phaseUnit (brownianGridLinearForm P τ u n ω) ∂P.law) *
        ((Real.exp (brownianGridVariance τ u n/2) : ℂ) *
          (Real.exp (-brownianGridVariance τ u n/2) : ℂ)) := by rw [hCancel, mul_one]
    _ = _ := by rw [← mul_assoc, hComp, mul_comm]

/-- Successive increments on an arbitrary nondecreasing grid have their exact
independent planar Gaussian characteristic, allowing repeated grid times. -/
theorem integral_phaseUnit_brownianGridLinearForm_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (u : ℕ → ℝ × ℝ) (n : ℕ) :
    (∫ ω, phaseUnit (brownianGridLinearForm P τ u n ω) ∂P.law) =
      (Real.exp (-brownianGridVariance τ u n/2) : ℂ) := by
  simpa using
    integral_marked_phaseUnit_brownianGridLinearForm_eq hN τ hτ u n (fun _ => 1)
      measurable_const (Eventually.of_forall fun _ => by norm_num)

/-- Two independent probability realizations supply two independent Brownian
copies with the sum of their exact grid variances. -/
theorem integral_phaseUnit_brownianGridLinearForm_prod_eq {P Q : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure Q.law]
    (hP : IsBrownianNoise P) (hQ : IsBrownianNoise Q)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (u v : ℕ → ℝ × ℝ) (n : ℕ) :
    (∫ z : P.Sample × Q.Sample,
      phaseUnit (brownianGridLinearForm P τ u n z.1+brownianGridLinearForm Q τ v n z.2)
      ∂P.law.prod Q.law) =
      (Real.exp (-(brownianGridVariance τ u n+brownianGridVariance τ v n)/2) : ℂ) := by
  simp_rw [phaseUnit_add]
  calc
    _ = (∫ ω, phaseUnit (brownianGridLinearForm P τ u n ω) ∂P.law) *
        (∫ ω, phaseUnit (brownianGridLinearForm Q τ v n ω) ∂Q.law) := by
      convert! (integral_prod_mul (μ := P.law) (ν := Q.law)
        (fun ω => phaseUnit (brownianGridLinearForm P τ u n ω))
        (fun ω => phaseUnit (brownianGridLinearForm Q τ v n ω))) using 1
    _ = _ := by
      rw [integral_phaseUnit_brownianGridLinearForm_eq hP τ hτ,
        integral_phaseUnit_brownianGridLinearForm_eq hQ τ hτ]
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring

/-- The two-copy formula with the combined variance written as one finite sum. -/
theorem integral_phaseUnit_brownianGridLinearForm_two_copies_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (u v : ℕ → ℝ × ℝ) (n : ℕ) :
    (∫ z : P.Sample × P.Sample,
      phaseUnit (brownianGridLinearForm P τ u n z.1+brownianGridLinearForm P τ v n z.2)
      ∂P.law.prod P.law) =
      (Real.exp (-(∑ i ∈ Finset.range n, (τ (i+1)-τ i)*
        ((u i).1^2+(u i).2^2+(v i).1^2+(v i).2^2))/2) : ℂ) := by
  rw [integral_phaseUnit_brownianGridLinearForm_prod_eq hN hN τ hτ]
  have hV : brownianGridVariance τ u n+brownianGridVariance τ v n =
      ∑ i ∈ Finset.range n, (τ (i+1)-τ i)*
        ((u i).1^2+(u i).2^2+(v i).1^2+(v i).2^2) := by
    unfold brownianGridVariance
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hV]

end SineBetaTailTriviality
end
