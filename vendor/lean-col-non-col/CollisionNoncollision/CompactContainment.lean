module

public import CollisionNoncollision.CompactContainmentExcessive

/-! Compact form subnests with vanishing quasi-continuous equilibrium potentials. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem exists_nest_equilibrium_sequence_qe_subsequence {μ : Law} (hcl : Closable μ)
    {F : ℕ → Set Configuration} (hF : IsNest μ F) :
    ∃ (e : ℕ → Configuration → ℝ) (ns : ℕ → ℕ),
      (∀ n, Measurable (e n) ∧ ClosedDomain μ (e n) ∧ QuasiContinuous μ (e n) ∧
        (∀ θ, e n θ ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ θ ∂(μ : Measure Configuration).restrict (F n)ᶜ, e n θ = 1) ∧
        QuasiEverywhere μ (fun θ => θ ∉ F n → e n θ = 1) ∧
        formNormSq μ (e n) = openCapacity μ (F n)ᶜ) ∧
      Tendsto (fun n => formNormSq μ (e n)) atTop (𝓝 0) ∧
      StrictMono ns ∧ QuasiEverywhere μ (fun θ => Tendsto (fun n => e (ns n) θ) atTop (𝓝 0)) ∧
      (∀ n (t : Time), QuasiEverywhere μ (fun θ => Real.exp (-(t : ℝ)) *
        (∫ η, e n η ∂properFormTransitionKernel hcl t θ) ≤ e n θ)) := by
  choose e hem hed heq he01 heone hecost using fun n =>
    exists_borel_quasiContinuous_unit_equilibrium hcl (F n)ᶜ
  have hnorm : Tendsto (fun n => formNormSq μ (e n)) atTop (𝓝 0) := by
    simpa only [hecost] using hF.compl_openCapacity_tendsto_zero
  have hnorm' : Tendsto (fun n => formNormSq μ (e n - (fun _ : Configuration => (0 : ℝ)))) atTop (𝓝 0) := by
    change Tendsto (fun n => formNormSq μ (e n - 0)) atTop (𝓝 0)
    simpa only [sub_zero] using hnorm
  obtain ⟨ns, hns, hpoint⟩ := exists_strictMono_quasiEverywhere_tendsto_of_formNormSq_tendsto_zero
    hcl e (fun _ => 0) hed (closedDomain_const μ 0) heq (quasiContinuous_const μ 0) hnorm'
  refine ⟨e, ns, ?_, hnorm, hns, hpoint, ?_⟩
  · intro n
    exact ⟨hem n, hed n, heq n, he01 n, heone n,
      quasiEverywhere_unit_equilibrium_eq_one_on_open hcl (hF.2.1 n).isOpen_compl (heq n) (heone n), hecost n⟩
  · intro n t
    exact quasiEverywhere_discounted_properFormTransitionKernel_equilibrium_le hcl
      (hem n) (hed n) (heq n) (heone n) (hecost n) (Eventually.of_forall (he01 n)) t

                                                                          
                                                                         
                                         
theorem exists_compact_containment_equilibrium_sequence {μ : Law} (hcl : Closable μ) :
    ∃ (F : ℕ → Set Configuration) (e : ℕ → Configuration → ℝ),
      IsNest μ F ∧ (∀ n, IsCompact (F n)) ∧
      (∀ n, Measurable (e n) ∧ ClosedDomain μ (e n) ∧ QuasiContinuous μ (e n) ∧
        (∀ θ, e n θ ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ θ ∂(μ : Measure Configuration).restrict (F n)ᶜ, e n θ = 1) ∧
        QuasiEverywhere μ (fun θ => θ ∉ F n → e n θ = 1) ∧
        formNormSq μ (e n) = openCapacity μ (F n)ᶜ) ∧
      Tendsto (fun n => formNormSq μ (e n)) atTop (𝓝 0) ∧
      QuasiEverywhere μ (fun θ => Tendsto (fun n => e n θ) atTop (𝓝 0)) ∧
      (∀ n (t : Time), QuasiEverywhere μ (fun θ => Real.exp (-(t : ℝ)) *
        (∫ η, e n η ∂properFormTransitionKernel hcl t θ) ≤ e n θ)) := by
  obtain ⟨F, hF, hCompact⟩ := exists_compact_nest_of_closable hcl
  obtain ⟨e, ns, he, hnorm, hns, hpoint, hEx⟩ := exists_nest_equilibrium_sequence_qe_subsequence hcl hF
  have hNest : IsNest μ (fun n => F (ns n)) := hF.of_cofinal_superset
    (hF.1.comp hns.monotone) (fun n => hF.2.1 (ns n))
    (fun n => ⟨n, hF.1 (hns.id_le n)⟩)
  exact ⟨fun n => F (ns n), fun n => e (ns n), hNest, fun n => hCompact (ns n),
    fun n => he (ns n), hnorm.comp hns.tendsto_atTop, hpoint, fun n t => hEx (ns n) t⟩

end
end CollisionNoncollision
end
