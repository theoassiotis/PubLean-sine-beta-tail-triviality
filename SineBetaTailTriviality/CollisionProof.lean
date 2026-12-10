module

public import SineBetaTailTriviality.CollisionConsequences
public import SineBetaTailTriviality.SineFormIrreducibility
public import SineBetaTailTriviality.SubcriticalCollisionCapacity

@[expose] public section

namespace SineBetaTailTriviality

/-- Diffusion existence also supplies the semigroup realization in Corollary 1.3. -/
theorem corollary_1_3_of_associatedDiffusion (hExists : AssociatedDiffusionExists) : corollary_1_3 :=
  corollary_1_3_of_semigroup_exists fun β hβ => (hExists β hβ).map PaperDiffusion.toPaperSemigroup

/-- Corollary 1.4 with the diffusion, capacity dichotomy and general hitting
principles isolated as the remaining inputs. Sineβ form irreducibility is proved. -/
theorem corollary_1_4_of_associated_capacity
    (hExists : AssociatedDiffusionExists) (hCapacity : SineCollisionCapacity)
    (hHitting : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)),
      PositiveCapacityHittingFor X)
    (hPolarity : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)),
      CapacityPolarityFor X) : corollary_1_4 :=
  corollary_1_4_of_capacity_and_hitting hExists hCapacity
    (fun β hβ _ => sineBeta_formIrreducible β hβ) hHitting hPolarity

/-- The checked subcritical trace leaves only the polar side of the capacity dichotomy. -/
theorem sineCollisionCapacity_of_polar_capacity
    (hCapacity : ∀ (β : ℝ) (hβ : 0 < β), 1 ≤ β →
      capacity (sineBetaLaw β hβ) collisionSet = 0) : SineCollisionCapacity := by
  intro β hβ
  refine ⟨?_, hCapacity β hβ⟩
  intro hZero
  by_contra! hSub
  exact (sineBeta_collisionCapacity_pos β hβ hSub).ne' hZero

/-- Corollary 1.4 with the subcritical capacity and form irreducibility checked. -/
theorem corollary_1_4_of_polar_capacity
    (hExists : AssociatedDiffusionExists)
    (hCapacity : ∀ (β : ℝ) (hβ : 0 < β), 1 ≤ β →
      capacity (sineBetaLaw β hβ) collisionSet = 0)
    (hHitting : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)),
      PositiveCapacityHittingFor X)
    (hPolarity : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)),
      CapacityPolarityFor X) : corollary_1_4 :=
  corollary_1_4_of_associated_capacity hExists (sineCollisionCapacity_of_polar_capacity hCapacity)
    hHitting hPolarity

end SineBetaTailTriviality

end
