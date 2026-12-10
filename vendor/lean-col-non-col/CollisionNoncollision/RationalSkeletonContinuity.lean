module

public import CollisionNoncollision.CanonicalRationalPath
public import CollisionNoncollision.RationalContinuityCriterion
public import CollisionNoncollision.RationalSkeletonLimits
public import CollisionNoncollision.RationalSkeletonTraceShift
public import CollisionNoncollision.RationalStationaryNoJumpsEstimates
public import CollisionNoncollision.RationalShiftExceptional

/-! The actual form skeleton is supported by genuine continuous
trajectories from capacity-quasi-every initial configuration. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal ProbabilityTheory Topology

noncomputable section

attribute [local instance] configurationPathMetric

private theorem tendsto_rational_zero_sequence_add (r : ℚ≥0) :
    Tendsto (fun n => r + rationalTimeApproximation 0 n) atTop (rationalRight (r : ℝ)) := by
  apply tendsto_comap_iff.mpr
  apply tendsto_nhdsWithin_iff.mpr
  have hT : Tendsto (fun n => ((rationalTimeApproximation 0 n : ℚ≥0) : ℝ)) atTop (𝓝 0) := by
    have h := (NNReal.continuous_coe.tendsto 0).comp (tendsto_rationalTimeApproximation 0)
    exact h
  refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [Function.comp_def, rationalRealClock, NNRat.cast_add, add_zero] using
      (tendsto_const_nhds (x := (r : ℝ))).add hT
  · change (r : ℝ) < ((r + rationalTimeApproximation 0 n : ℚ≥0) : ℝ)
    rw [NNRat.cast_add]
    exact lt_add_of_pos_right _ (show (0 : ℝ) < (rationalNNReal (rationalTimeApproximation 0 n) : ℝ) from
      lt_rationalTimeApproximation 0 n)

private theorem tracevalue_of_rational_zero_sequence {ω : ℚ≥0 → Configuration}
    (hSeq : ∀ r : ℚ≥0, Tendsto (fun n => ω (r + rationalTimeApproximation 0 n)) atTop (𝓝 (ω r)))
    {t : ℝ} {y : Configuration} (hRight : Tendsto ω (rationalRight t) (𝓝 y))
    (r : ℚ≥0) (hr : (r : ℝ) = t) : ω r = y :=
  tendsto_nhds_unique (hSeq r) (hRight.comp (hr ▸ tendsto_rational_zero_sequence_add r))

set_option maxHeartbeats 1000000 in
theorem exists_rationalSkeleton_good_continuous {μ : Law} (hcl : Closable μ)
    {N : Set Configuration} (hN : MeasurableSet N) (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ (∀ k, IsCompact (F k)) ∧
      QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, CanonicalRationalPathGood F ω) := by
  let L := rationalMarkovKernel K hCK
  have hQN : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    simpa only [QuasiEverywhere, not_not, ofPred_mem_eq] using hNcap
  have hAgree (q : ℚ≥0) : QuasiEverywhere μ (fun θ => K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ) :=
    hQN.mono fun θ hθ => hGood θ hθ q
  obtain ⟨F, hF, hComp, hLim⟩ := exists_rationalSkeleton_compact_stateLimits hcl hN hNcap K hCK h0 hGood
  have hExists : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ,
      ∃ η : Configuration, Tendsto (fun n => ω (rationalTimeApproximation 0 n)) atTop (𝓝 η)) := by
    refine hLim.mono fun θ hθ => hθ.mono fun ω hω => ?_
    obtain ⟨x, hx⟩ := hω.2.1 0 le_rfl
    have h0Seq : Tendsto (rationalTimeApproximation 0) atTop (rationalRight 0) := by
      simpa only [zero_add, NNRat.cast_zero] using tendsto_rational_zero_sequence_add 0
    exact ⟨x, hx.comp h0Seq⟩
  have hSeq := quasiEverywhere_rationalSkeleton_all_rational_traces_of_exists hcl K hCK h0 hAgree
    (rationalTimeApproximation 0)
    (fun n => NNRat.cast_pos.mp (lt_rationalTimeApproximation 0 n)) (tendsto_rationalTimeApproximation 0) hExists
  let p (ω : ℚ≥0 → Configuration) : Prop := ∀ r : ℚ≥0,
    Tendsto (fun n => ω (r + rationalTimeApproximation 0 n)) atTop (𝓝 (ω r))
  have hp : MeasurableSet {ω | p ω} := by
    simp only [p, ofPred_forall]
    exact MeasurableSet.iInter fun r => measurableSet_tendsto_configuration
      (fun n (ω : ℚ≥0 → Configuration) => ω (r + rationalTimeApproximation 0 n))
      (fun n => measurable_pi_apply _) (fun ω => ω r)
      (measurable_pi_apply r)
  have hSeqMixed : ∀ᵐ ω ∂((μ : Measure Configuration).bind L), p ω := by
    apply ae_iff.mpr
    have hBad : MeasurableSet {ω | ¬p ω} := hp.compl
    rw [Measure.bind_apply hBad L.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero ((ae_of_quasiEverywhere hSeq).mono fun _ h => ae_iff.mp h)
  have hMixed : ∀ᵐ ω ∂((μ : Measure Configuration).bind L), RationalHasNoJumps ω := by
    filter_upwards [hSeqMixed, ae_mixed_rational_oneSided_limits_eq hcl hCK (fun q =>
      ae_of_quasiEverywhere (hAgree q))] with ω hω hNo t ht x y hx hy
    exact hNo t ht x y hx hy (tracevalue_of_rational_zero_sequence hω hy)
  have hNo := quasiEverywhere_rationalShift_ae_of_mixed_ae hcl hNcap K hCK hGood hMixed
  refine ⟨F, hF, hComp, (QuasiEverywhere.and hcl (QuasiEverywhere.and hcl hLim hSeq) hNo).mono ?_⟩
  rintro θ ⟨⟨hθLim, hθSeq⟩, hθNo⟩
  filter_upwards [hθLim, hθSeq, hθNo] with ω hω hωS hωN
  have hTrace : RationalTraceAgrees ω := by
    intro r
    obtain ⟨x, hx⟩ := hω.2.1 (r : ℝ) (NNRat.cast_nonneg r)
    rwa [← tracevalue_of_rational_zero_sequence hωS hx r rfl] at hx
  exact isContinuousRationalTrajectory_of_noJumps hω.1 hω.2 hTrace
    (rational_hasNoJumps_of_positive_shifts hωN)

end

end CollisionNoncollision

end
