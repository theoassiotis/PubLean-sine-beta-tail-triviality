module

public import CollisionNoncollision.OpenEquilibriumIdentity
public import CollisionNoncollision.PathExceptionalAvoidance

/-! Upgrade of mixed polarity to q.e. polarity when the deterministic-time
Markov identity has been extended to the entire future hitting event. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

def hitsAfterTime (A : Set Configuration) (t : Time) : Set Path :=
  {ω | ∃ s : Time, t ≤ s ∧ ω.val s ∈ Sum.inl '' A}

/-- The remaining path-Markov extension for the collision event, at the
countable sequence of positive times needed for polarity. -/
def FutureHitMarkovIdentity {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) : Prop :=
  ∀ n : ℕ, QuasiEverywhere μ (fun θ =>
    let t : Time := ((n : Time) + 1)⁻¹
    X.laws θ (hitsAfterTime A t) =
      ∫⁻ ω, Sum.elim (hitProbability X A) (fun _ => 0) (ω.val t) ∂X.laws θ)

theorem quasiEverywhere_hitProbability_eq_zero_of_mixed_of_future_identity {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) {A : Set Configuration}
    (hA : MeasurableSet A) (hHits : MeasurableSet (hits A)) (hcap : capacity μ A = 0)
    (hMixed : mixedHitProbability X A = 0) (hMarkov : FutureHitMarkovIdentity X A) :
    QuasiEverywhere μ (fun θ => hitProbability X A θ = 0) := by
  have hMeas : Measurable (hitProbability X A) := X.laws.measurable_coe hHits
  let N := {θ | 0 < hitProbability X A θ}
  have hN : MeasurableSet N := measurableSet_lt measurable_const hMeas
  have hInt : (∫⁻ θ, hitProbability X A θ ∂(μ : Measure Configuration)) = 0 := by
    exact (Measure.bind_apply hHits X.laws.aemeasurable).symm.trans hMixed
  have hAE : ∀ᵐ θ ∂(μ : Measure Configuration), hitProbability X A θ = 0 :=
    (lintegral_eq_zero_iff hMeas).mp hInt
  have hNN : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ N :=
    hAE.mono fun θ hθ => by simp [N, hθ]
  have hN0 : (μ : Measure Configuration) N = 0 := by
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hNN)
  let times (n : ℕ) : Time := ((n : Time) + 1)⁻¹
  have ht (n : ℕ) : 0 < times n := by dsimp [times]; positivity
  have ht0 : Tendsto times atTop (𝓝 0) := by
    have ht' : Tendsto (fun n : ℕ => (n : Time) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0 : Time) ≤ 1 from zero_le_one))
        (tendsto_natCast_atTop_atTop (R := Time))
    exact tendsto_inv_atTop_zero.comp ht'
  have hAvoid := X.quasiEverywhere_ae_countable_pathEval_not_mem_null hcl times ht hN hN0
  have hStart := X.quasiEverywhere_ae_pathEval_not_mem_capacity_null hcl 0 hA hcap
  have hMarkov' := QuasiEverywhere.forall_countable hcl hMarkov
  refine (QuasiEverywhere.and hcl hStart (QuasiEverywhere.and hcl hAvoid hMarkov')).mono ?_
  rintro θ ⟨hAt0, hAtTimes, hAfter⟩
  have hAfter0 (n : ℕ) : X.laws θ (hitsAfterTime A (times n)) = 0 := by
    calc
      _ = ∫⁻ ω, Sum.elim (hitProbability X A) (fun _ => 0) (ω.val (times n)) ∂X.laws θ := hAfter n
      _ = ∫⁻ _ω, (0 : ℝ≥0∞) ∂X.laws θ := by
        apply lintegral_congr_ae
        filter_upwards [hAtTimes] with ω hω
        cases he : ω.val (times n) with
        | inl γ =>
          have hγ : γ ∉ N := fun hg => hω n ⟨γ, hg, he.symm⟩
          exact le_antisymm (le_of_not_gt hγ) bot_le
        | inr _ => rfl
      _ = 0 := lintegral_zero
  let E : Set Path := {ω | ω.val 0 ∈ Sum.inl '' A}
  have hE0 : X.laws θ E = 0 := by
    simpa only [E, not_not, mem_ofPred_eq] using (ae_iff.mp hAt0)
  have hSub : hits A ⊆ E ∪ ⋃ n, hitsAfterTime A (times n) := by
    intro ω hω
    obtain ⟨t, γ, hγ, hg⟩ := (mem_hits_iff A ω).mp hω
    rcases eq_or_lt_of_le (show (0 : Time) ≤ t from bot_le) with ht' | ht'
    · subst t
      exact Or.inl ⟨γ, hγ, hg.symm⟩
    · obtain ⟨n, hn⟩ := (ht0.eventually (eventually_lt_nhds ht')).exists
      exact Or.inr (mem_iUnion.mpr ⟨n, ⟨t, hn.le, γ, hγ, hg.symm⟩⟩)
  exact measure_mono_null hSub (measure_union_null hE0 (measure_iUnion_null hAfter0))

theorem quasiEverywhere_collision_polar_of_open_equilibrium_and_future_identity {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenEquilibriumIdentity X)
    (hFuture : FutureHitMarkovIdentity X collision) (hcap : capacity μ collision = 0) :
    QuasiEverywhere μ (fun θ => hitProbability X collision θ = 0) :=
  quasiEverywhere_hitProbability_eq_zero_of_mixed_of_future_identity hcl X
    measurableSet_collision measurableSet_hits_collision hcap
    (mixedHitProbability_eq_zero_of_capacity_eq_zero_of_open_bounds X
      (openHittingBounds_of_equilibriumIdentity X hOpen) hcap) hFuture

end

end CollisionNoncollision

end
