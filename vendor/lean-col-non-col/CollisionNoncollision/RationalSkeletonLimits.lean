module

public import CollisionNoncollision.CountableCompactRefinement
public import CollisionNoncollision.ResolventProbeSeparation
public import CollisionNoncollision.RationalSkeletonCompactContainment
public import CollisionNoncollision.RationalStateLimits
public import CollisionNoncollision.RationalSupermartingaleLimits

/-! Under the form's actual rational path law, the vague one-sided limits
exist simultaneously at every time, from capacity-quasi-every start. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

private theorem tendsto_of_discountedSkeletonObservable {E : Type*} (a : ℝ) (e : E → ℝ)
    {ω : ℚ≥0 → E} {t c : ℝ} {l : Filter ℚ≥0}
    (hClock : Tendsto rationalRealClock l (𝓝 t))
    (h : Tendsto (fun q => discountedSkeletonObservable a e q ω) l (𝓝 c)) :
    Tendsto (e ∘ ω) l (𝓝 (Real.exp (a * t) * c)) := by
  have hExp := (Real.continuous_exp.tendsto (a * t)).comp (hClock.const_mul a)
  refine (hExp.mul h).congr fun q => ?_
  change Real.exp (a * (q : ℝ)) * (Real.exp (-a * (q : ℝ)) * e (ω q)) = e (ω q)
  rw [← mul_assoc, ← Real.exp_add, show a * (q : ℝ) + -a * (q : ℝ) = 0 by ring,
    Real.exp_zero, one_mul]

                                                                          
                                                
theorem exists_rationalSkeleton_compact_stateLimits {μ : Law} (hcl : Closable μ)
    {N : Set Configuration} (hN : MeasurableSet N) (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ (∀ k, IsCompact (F k)) ∧
      QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
        (∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k) ∧
        HasRationalStateLimits ω) := by
  obtain ⟨e, a, A, hA, he, hEx, hSep⟩ := exists_countable_bounded_excessive_probes_separating_qe hcl
  obtain ⟨F, hF, hComp, hAvoid, hCont⟩ :=
    exists_compact_nest_for_countably_quasiContinuous hcl e (fun n => (he n).2.2.1) hA
  have hCompact := quasiEverywhere_rationalSkeleton_containment_of_compactNest
    hcl hN hNcap K hCK h0 hGood F hF hComp
  have hSM := QuasiEverywhere.forall_countable hcl (fun n =>
    quasiEverywhere_discounted_rationalSkeleton_supermartingale hcl hN hNcap K hCK h0 hGood (a n)
      (he n).2.1 (he n).2.2.2 (fun q => hEx n (rationalNNReal q)))
  refine ⟨F, hF, hComp, (QuasiEverywhere.and hcl hCompact hSM).mono ?_⟩
  rintro θ ⟨hθF, hθSM⟩
  have hBound (n : ℕ) (q : ℚ≥0) : ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
      |discountedSkeletonObservable (a n) (e n) q ω| ≤ 1 := by
    apply Eventually.of_forall
    intro ω
    have hExp : Real.exp (-a n * (q : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (he n).1.le) (NNRat.cast_nonneg q))
    rw [discountedSkeletonObservable, abs_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) ((he n).2.2.2 (ω q)).1)]
    exact (mul_le_mul_of_nonneg_right hExp ((he n).2.2.2 (ω q)).1).trans
      (by simpa only [one_mul] using ((he n).2.2.2 (ω q)).2)
  have hAll := ae_all_iff.mpr fun n => rational_supermartingale_ae_all_oneSided_limits
    (hθSM n) (hBound n)
  filter_upwards [hθF, hAll] with ω hωF hω
  have hContain (m : ℕ) : ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k := by
    obtain ⟨k, hk⟩ := hωF m
    exact ⟨k, fun q hq => hk q (show (rationalNNReal q : ℝ) ≤ (m : ℝ) from
      NNReal.coe_le_coe.mpr hq)⟩
  refine ⟨hContain, hasRationalStateLimits_of_compact_probes hComp e hCont
    (fun k x hx y hy hxy => hSep x ((disjoint_left.mp (hAvoid k)) hx)
      y ((disjoint_left.mp (hAvoid k)) hy) hxy) hContain ?_ ?_⟩
  · intro n t _
    obtain ⟨c, hc⟩ := (hω n t).1
    exact ⟨_, tendsto_of_discountedSkeletonObservable (a n) (e n)
      (tendsto_comap.mono_right nhdsWithin_le_nhds) hc⟩
  · intro n t _
    obtain ⟨c, hc⟩ := (hω n t).2
    exact ⟨_, tendsto_of_discountedSkeletonObservable (a n) (e n)
      (tendsto_comap.mono_right nhdsWithin_le_nhds) hc⟩

end

end CollisionNoncollision

end
