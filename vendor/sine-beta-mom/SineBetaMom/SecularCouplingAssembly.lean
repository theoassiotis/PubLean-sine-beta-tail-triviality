module

public import SineBetaMom.SecularProducts
public import SineBetaMom.ZetaObservation

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

/-- The Li–Valkó reference coupling and canonical secular product at positive
Jacobi tilt. This input uses the pre-product limit from Proposition 2.7.
The symmetric product and its law are obtained separately. -/
def LiValkoSecularReference : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ →
    ∃ (Q : PhaseModel) (ξ : Q.Sample → ℂ → ℂ),
      IsPhaseModel Q β δ ∧ Nonempty (JacobiSecularCoupling β δ Q ξ) ∧
        (∀ᵐ ω ∂Q.law, ∀ x ∈ phasePoints Q ω, deriv (ξ ω) (x : ℂ) ≠ 0) ∧
        (∀ᵐ ω ∂Q.law, HasNormalizedGenusOneProduct (ξ ω) (phasePoints Q ω))

/-- Existence of the paper's normalized zeta realization on the reference space.
Propositions 2.10 and 2.8 supply the Cartwright and symmetric product arguments. -/
theorem zetaExistence_of_liValkoSecularReference (hRef : LiValkoSecularReference)
    (hLevin : RealZeroCartwrightFactorization) (hsharp : theorem2_11) : zetaExistence := by
  intro β δ hβ hδ
  obtain ⟨Q, ξ, hQ, ⟨C⟩, hSimple, hGenus⟩ := hRef β δ hβ hδ
  exact ⟨Q, ξ, hQ, isZeta_of_secularCoupling C hQ hsharp hβ hδ hLevin hSimple hGenus⟩

/-- The post-identification compact-uniform coupling is transported from the
Li–Valkó reference model to any realization with the same joint point-count law. -/
theorem jacobiZetaCouplingExistence_of_liValkoSecularReference (hRef : LiValkoSecularReference)
    (hLevin : RealZeroCartwrightFactorization) (hUnique : phaseCountLawUnique)
    (hsharp : theorem2_11) : jacobiZetaCouplingExistence := by
  intro β δ hβ hδ P ζ hP hζ
  obtain ⟨Q, ξ, hQ, ⟨C⟩, hSimple, hGenus⟩ := hRef β δ hβ hδ
  have hξ := isZeta_of_secularCoupling C hQ hsharp hβ hδ hLevin hSimple hGenus
  have := hP.1
  have := hQ.1
  obtain ⟨Z, hZ, hZeq⟩ := exists_measurable_continuousMap_version hζ.1
    (hζ.2.mono fun _ h => h.2.1.continuous)
  obtain ⟨X, hX, hXeq⟩ := exists_measurable_continuousMap_version hξ.1
    (hξ.2.mono fun _ h => h.2.1.continuous)
  have hCount := phasePointObservation_law_eq_of_unique hUnique hβ hδ.le hP hQ
  have hLaw := compactOpenZeta_map_eq_of_phasePointObservation_law_eq hP hQ hζ hξ hCount hZ hX hZeq hXeq
  refine jacobiZetaCoupling_of_limitLaw Q.law hX hZ hZeq hLaw C.angles C.finiteLaw ?_
  filter_upwards [C.locallyUniform, hXeq] with ω hlim hXω
  rwa [hXω]

end SineBetaMom

end
