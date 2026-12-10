module

public import SineBetaTailTriviality.Companion.CanonicalToTail
public import SineBetaTailTriviality.Companion.PaperSemigroupUniqueness
public import SineBetaTailTriviality.Companion.TailVersionLaw
public import SineBetaTailTriviality.Companion.TailPathHittingBridge
public import SineBetaTailTriviality.CollisionProof

@[expose] public section

namespace SineBetaTailTriviality

private theorem companion_closable_of_sineBeta (β : ℝ) (hβ : 0 < β) :
    CollisionNoncollision.Closable (sineBetaLaw β hβ) :=
  CollisionNoncollision.closable_of_canonicalDLR (sineBetaLaw_canonicalDLR β hβ)
    ((SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)
    (sineBetaLaw_numberRigid β hβ)

/-- The properly associated reversible diffusion exists for each native Sineβ law. -/
theorem sineBeta_associatedDiffusionExists : AssociatedDiffusionExists :=
  fun β hβ => CollisionNoncollision.nonempty_paperDiffusion_of_companion_closable
    (companion_closable_of_sineBeta β hβ)

/-- Corollary 1.3 of Assiotis–Suzuki, arXiv:2610.10849v1. -/
theorem corollary_1_3_proof : corollary_1_3 :=
  corollary_1_3_of_associatedDiffusion sineBeta_associatedDiffusionExists

/-- The original tail-paper record determines the companion path law
outside a set of zero capacity for the same native Sineβ form. -/
theorem sineBeta_quasiEverywhere_associated_path_law
    (β : ℝ) (hβ : 0 < β) (Y : PaperDiffusion (sineBetaLaw β hβ)) :
    ∃ X : CollisionNoncollision.ProperlyAssociatedDiffusion (sineBetaLaw β hβ),
      CollisionNoncollision.QuasiEverywhere (sineBetaLaw β hβ)
        (fun θ => X.laws θ = CollisionNoncollision.tailPathKernelIntoReceiving Y θ) := by
  let μ := sineBetaLaw β hβ
  have hcl := companion_closable_of_sineBeta β hβ
  obtain ⟨X, hAction⟩ :=
    CollisionNoncollision.exists_properlyAssociatedDiffusion_with_formSemigroup_action hcl
  refine ⟨X, CollisionNoncollision.quasiEverywhere_pathLaw_eq_tail_of_semigroup
    hcl X hAction Y ?_⟩
  intro t
  exact Y.toPaperSemigroup.apply_eq_of_realizesForm
    (CollisionNoncollision.receivingPaperSemigroup μ hcl) t

/-- Corollary 1.4 of Assiotis–Suzuki, arXiv:2610.10849v1. -/
theorem corollary_1_4_proof : corollary_1_4 :=
  CollisionNoncollision.tail_corollary14_of_associated_path_bridge
    sineBeta_associatedDiffusionExists sineBeta_quasiEverywhere_associated_path_law

end SineBetaTailTriviality

end
