module

/- Sineβ irreducibility and collision hitting
   between the Sineβ and collision/noncollision interfaces. -/

public import SineBetaTailTriviality.SineFormIrreducibility
public import SineBetaTailTriviality.Companion.TailFactorialKernelBridge
public import SineBetaTailTriviality.Companion.TailCoreCapacityBridge
public import CollisionNoncollision.AllTimeExceptionalAvoidance

@[expose] public section

/-! Exact Sineβ tail irreducibility and hitting on the
collision paper's canonical diffusion interface. -/

namespace CollisionNoncollision

open MeasureTheory Set

theorem sineBeta_receiving_irreducible_of_checked_tail {β : ℝ} {μ : Law}
    (hβ : 0 < β) (hμ : SineBetaDLR.IsSineBeta β μ) : Irreducible μ := by
  have hNative := SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ
  rw [hμ.unique hNative]
  exact tail_formIrreducible_to_receiving (theorem15 β _ hβ hNative).1
    (SineBetaTailTriviality.sineBeta_formIrreducible β hβ)

theorem sineBeta_collision_qe_dichotomy_of_checked_tail {β : ℝ} {μ : Law}
    (hβ : 0 < β) (hμ : SineBetaDLR.IsSineBeta β μ) :
    Nonempty (ProperlyAssociatedDiffusion μ) ∧
      (capacity μ collision = 0 ↔ 1 ≤ β) ∧
      ∀ X : ProperlyAssociatedDiffusion μ,
        (1 ≤ β → QuasiEverywhere μ (fun θ => hitProbability X collision θ = 0)) ∧
        (β < 1 → 0 < capacity μ collision ∧
          QuasiEverywhere μ (fun θ => hitProbability X collision θ = 1)) := by
  obtain ⟨_hcl, _hQR, hEx, hCap, _hPos, hPath⟩ := theorem15 β μ hβ hμ
  refine ⟨hEx, hCap, fun X => ⟨(hPath X).1.mpr, fun hsub => ?_⟩⟩
  exact sineBeta_subcritical_hit_one_of_irreducible hβ hsub hμ
    (sineBeta_receiving_irreducible_of_checked_tail hβ hμ) X

                                                                     
                                                             
theorem tail_native_capacity_and_collision_qe_for_receiving_versions
    (β : ℝ) (hβ : 0 < β) :
    let μ := SineBetaTailTriviality.sineBetaLaw β hβ
    Nonempty (ProperlyAssociatedDiffusion μ) ∧
      (SineBetaTailTriviality.capacity μ SineBetaTailTriviality.collisionSet = 0 ↔ 1 ≤ β) ∧
      ∀ X : ProperlyAssociatedDiffusion μ,
        (1 ≤ β → SineBetaTailTriviality.QuasiEverywhere μ
          (fun θ => hitProbability X SineBetaTailTriviality.collisionSet θ = 0)) ∧
        (β < 1 → 0 < SineBetaTailTriviality.capacity μ SineBetaTailTriviality.collisionSet ∧
          SineBetaTailTriviality.QuasiEverywhere μ
            (fun θ => hitProbability X SineBetaTailTriviality.collisionSet θ = 1)) := by
  let μ := SineBetaTailTriviality.sineBetaLaw β hβ
  have hμ : SineBetaDLR.IsSineBeta β μ := SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ
  have hcl := (theorem15 β μ hβ hμ).1
  obtain ⟨hEx, hCap, hPaths⟩ := sineBeta_collision_qe_dichotomy_of_checked_tail hβ hμ
  have hSet : SineBetaTailTriviality.collisionSet = collision := rfl
  simp only [hSet]
  have hCapEq := tail_capacity_eq_receiving μ hcl collision
  refine ⟨hEx, ?_, fun X => ⟨?_, ?_⟩⟩
  · change SineBetaTailTriviality.capacity μ collision = 0 ↔ 1 ≤ β
    rw [hCapEq]
    exact hCap
  · intro h
    exact (tail_quasiEverywhere_iff_receiving hcl _).mpr ((hPaths X).1 h)
  · intro h
    refine ⟨?_, (tail_quasiEverywhere_iff_receiving hcl _).mpr ((hPaths X).2 h).2⟩
    change 0 < SineBetaTailTriviality.capacity μ collision
    rw [hCapEq]
    exact ((hPaths X).2 h).1

theorem exists_tail_capacity_null_good_exceptional_set_for_receiving
    {μ : Law} (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) :
    ∃ N : Set Configuration, MeasurableSet N ∧ SineBetaTailTriviality.capacity μ N = 0 ∧
      ∀ θ ∉ N, StartsAt X.laws θ ∧ StrongMarkovAt X.laws θ ∧
        (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) ∧
        (∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ∉ Sum.inl '' N) := by
  simpa only [tail_capacity_eq_receiving μ hcl] using
    exists_measurable_allTime_good_exceptional_set hcl X

end CollisionNoncollision

end
