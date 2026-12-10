module

/- Associated path laws and collision hitting
   between the Sineβ and collision/noncollision interfaces. -/

public import SineBetaTailTriviality.Companion.CanonicalPathMap
public import SineBetaTailTriviality.Companion.TailCollisionHandoff

@[expose] public section

                                                                            
                                                                         

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

theorem preimage_tailPathToCanonical_hits (A : Set Configuration) :
    tailPathToCanonical ⁻¹' hits A = SineBetaTailTriviality.pathHits A := by
  ext w
  change tailPathToCanonical w ∈ hits A ↔ ∃ t, w.at t ∈ A
  rw [mem_hits_iff]
  constructor
  · rintro ⟨t, θ, hθ, hEq⟩
    exact ⟨t, (Sum.inl_injective hEq) ▸ hθ⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, w.at t, ht, rfl⟩

theorem preimage_tailPathToCanonical_collision :
    tailPathToCanonical ⁻¹' hits collision =
      {w | SineBetaTailTriviality.collisionTime w < ⊤} := by
  rw [preimage_tailPathToCanonical_hits]
  ext w
  exact (SineBetaTailTriviality.collisionTime_lt_top_iff w).symm

theorem tail_collision_probability_eq_receiving_path_map {μ : Law}
    (Y : SineBetaTailTriviality.PaperDiffusion μ) (θ : Configuration) :
    Y.law θ {w | SineBetaTailTriviality.collisionTime w < ⊤} =
      tailPathKernelIntoReceiving Y θ (hits collision) := by
  rw [tailPathKernelIntoReceiving,
    Kernel.map_apply' Y.law measurable_tailPathToCanonical θ measurableSet_hits_collision,
    preimage_tailPathToCanonical_collision]

/-- The exact tail Corollary 1.4 once its living-path process records
have been related to the canonical associated process records. -/
theorem tail_corollary14_of_associated_path_bridge
    (hExists : ∀ β : ℝ, ∀ hβ : 0 < β,
      Nonempty (SineBetaTailTriviality.PaperDiffusion (SineBetaTailTriviality.sineBetaLaw β hβ)))
    (hRepresent : ∀ β : ℝ, ∀ hβ : 0 < β,
      ∀ Y : SineBetaTailTriviality.PaperDiffusion (SineBetaTailTriviality.sineBetaLaw β hβ),
        ∃ X : ProperlyAssociatedDiffusion (SineBetaTailTriviality.sineBetaLaw β hβ),
          QuasiEverywhere (SineBetaTailTriviality.sineBetaLaw β hβ)
            (fun θ => X.laws θ = tailPathKernelIntoReceiving Y θ)) :
    SineBetaTailTriviality.corollary_1_4 := by
  intro β hβ
  refine ⟨hExists β hβ, fun Y => ?_⟩
  let μ := SineBetaTailTriviality.sineBetaLaw β hβ
  let : IsMarkovKernel Y.law := Y.probability
  have hμ : SineBetaDLR.IsSineBeta β μ := SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ
  have hcl := (theorem15 β μ hβ hμ).1
  obtain ⟨X, hX⟩ := hRepresent β hβ Y
  have hAvoid : QuasiEverywhere μ (fun θ => θ ∉ Y.exceptional) := by
    apply (tail_quasiEverywhere_iff_receiving hcl _).mp
    simpa only [SineBetaTailTriviality.QuasiEverywhere, not_not, ofPred_mem_eq] using Y.exceptional_capacity
  have hHit (θ : Configuration) (hθ : X.laws θ = tailPathKernelIntoReceiving Y θ) :
      Y.law θ {w | SineBetaTailTriviality.collisionTime w < ⊤} = hitProbability X collision θ := by
    rw [tail_collision_probability_eq_receiving_path_map, hitProbability, hθ]
  have hCommon := QuasiEverywhere.and hcl hAvoid hX
  have hPaths := (sineBeta_collision_qe_dichotomy_of_checked_tail hβ hμ).2.2 X
  constructor
  · intro hsub
    apply (tail_quasiEverywhere_iff_receiving hcl _).mpr
    exact (QuasiEverywhere.and hcl hCommon ((hPaths.2 hsub).2)).mono fun θ h =>
      ⟨h.1.1, (hHit θ h.1.2).trans h.2⟩
  · intro hsuper
    apply (tail_quasiEverywhere_iff_receiving hcl _).mpr
    refine (QuasiEverywhere.and hcl hCommon (hPaths.1 hsuper)).mono fun θ hθ => ⟨hθ.1.1, ?_⟩
    have hComp : {w | SineBetaTailTriviality.collisionTime w = ⊤} =
        {w | SineBetaTailTriviality.collisionTime w < ⊤}ᶜ := by
      ext w
      simp [lt_top_iff_ne_top]
    rw [hComp, measure_compl SineBetaTailTriviality.measurableSet_collisionTime_lt_top
      (measure_ne_top _ _), hHit θ hθ.1.2, hθ.2, measure_univ, tsub_zero]

end

end CollisionNoncollision

end
