module

public import CollisionNoncollision.CompactContainmentLocality

/-! Quasi-everywhere equilibrium excessivity for the actual proper form kernel. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem quasiEverywhere_discounted_properFormTransitionKernel_equilibrium_le
    {μ : Law} (hcl : Closable μ) {O : Set Configuration} {e : Configuration → ℝ}
    (hem : Measurable e) (hed : ClosedDomain μ e) (heq : QuasiContinuous μ e)
    (heone : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, e θ = 1)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    (t : Time) :
    QuasiEverywhere μ (fun θ => Real.exp (-(t : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl t θ) ≤ e θ) := by
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from bot_le) with hzero | ht
  · subst t
    apply QuasiEverywhere.mono (isNest_univ μ).quasiEverywhere_mem_iUnion
    intro θ _
    rw [properFormTransitionKernel_zero, Kernel.id_apply, integral_dirac]
    simp
  · have hKq := quasiContinuous_integral_properFormTransitionKernel hcl ht hem hed.choose_spec.1
    have hle : (fun θ => Real.exp (-(t : ℝ)) * (∫ η, e η ∂properFormTransitionKernel hcl t θ)) ≤ᵐ[
        (μ : Measure Configuration)] e := by
      filter_upwards [ae_integral_properFormTransitionKernel_eq hcl t hem hed.choose_spec.1,
        ae_discounted_formSemigroup_equilibrium_le hcl hed (heone.mono fun _ hh => hh.ge) hemin he01 t]
        with θ hK hθ
      rw [hK]
      exact hθ
    exact (hKq.smul (Real.exp (-(t : ℝ)))).quasiEverywhere_le_of_ae_le hcl heq hle

theorem quasiEverywhere_countable_discounted_properFormTransitionKernel_equilibrium_le
    {μ : Law} (hcl : Closable μ) {O : Set Configuration} {e : Configuration → ℝ}
    (hem : Measurable e) (hed : ClosedDomain μ e) (heq : QuasiContinuous μ e)
    (heone : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, e θ = 1)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {ι : Type*} [Countable ι] (times : ι → Time) :
    QuasiEverywhere μ (fun θ => ∀ i, Real.exp (-(times i : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl (times i) θ) ≤ e θ) :=
  QuasiEverywhere.forall_countable hcl fun i =>
    quasiEverywhere_discounted_properFormTransitionKernel_equilibrium_le hcl hem hed heq heone hemin he01 (times i)

end
end CollisionNoncollision
end
