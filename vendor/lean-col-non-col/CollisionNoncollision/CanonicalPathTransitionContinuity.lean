module

public import CollisionNoncollision.CanonicalPathNestContainment
public import CollisionNoncollision.CountableCompactRefinement
public import CollisionNoncollision.RationalPathMarginals

/-! Simultaneous path continuity of countably many rational transition responses. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem exists_compact_nest_countable_rational_transition_continuous
    {μ : Law} (hcl : Closable μ) {P : PathKernel} [IsMarkovKernel P]
    (hP : HasRationalFormMarginals hcl P) (f : ℕ → Configuration → ℝ)
    (hf : ∀ n, Continuous (f n)) (hf01 : ∀ n θ, f n θ ∈ Icc (0 : ℝ) 1) :
    ∃ G : ℕ → Set Configuration, IsNest μ G ∧ (∀ j, IsCompact (G j)) ∧
      ∀ j (r : ℚ≥0) (n : ℕ), ContinuousOn (transition P (rationalNNReal r) (f n)) (G j) := by
  have hfLp (n : ℕ) : MemLp (f n) 2 (μ : Measure Configuration) :=
    MemLp.of_bound (hf n).measurable.aestronglyMeasurable 1 (Eventually.of_forall fun θ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf01 n θ).1] using (hf01 n θ).2)
  have hZero : QuasiEverywhere μ (fun θ => ∀ n : ℕ, transition P 0 (f n) θ = f n θ) :=
    hP.mono fun θ hθ n => by
      have hh := transition_eq_of_marginal_eq hcl (hθ 0) (hf n).measurable
      simpa only [rationalNNReal_zero, properFormTransitionKernel_zero, Kernel.id_apply, integral_dirac] using hh
  let A := {θ : Configuration | ¬ ∀ n : ℕ, transition P 0 (f n) θ = f n θ}
  let g (p : ℚ≥0 × ℕ) := if p.1 = 0 then f p.2 else transition P (rationalNNReal p.1) (f p.2)
  have hg (p : ℚ≥0 × ℕ) : QuasiContinuous μ (g p) := by
    by_cases hp : p.1 = 0
    · simpa only [g, hp, ite_true] using quasiContinuous_of_continuous (hf p.2)
    · have hpos : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
      simpa only [g, hp, ite_false] using quasiContinuous_transition_of_rationalFormMarginals
        hcl hP (rationalNNReal_pos hpos) (hf p.2).measurable (hfLp p.2)
  obtain ⟨code, hcode⟩ := exists_surjective_nat (ℚ≥0 × ℕ)
  obtain ⟨G, hG, hComp, hAvoid, hCont⟩ := exists_compact_nest_for_countably_quasiContinuous hcl
    (fun i => g (code i)) (fun i => hg (code i)) (show capacity μ A = 0 from hZero)
  refine ⟨G, hG, hComp, fun j r n => ?_⟩
  by_cases hr : r = 0
  · subst r
    rw [rationalNNReal_zero]
    apply (hf n).continuousOn.congr
    intro θ hθG
    have hθA : θ ∉ A := (Set.disjoint_left.mp (hAvoid j)) hθG
    exact not_not.mp hθA n
  · obtain ⟨i, hi⟩ := hcode (r, n)
    have hh := hCont j i
    rw [hi] at hh
    simpa only [g, hr, ite_false] using hh

/-- On one quasi-everywhere set of starts, every continuous unit test and
every nonnegative rational transition response in a fixed countable family
is continuous along almost every reconstructed canonical path. -/
theorem quasiEverywhere_canonicalRationalPath_transition_responses_continuous
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hN : MeasurableSet N)
    (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    {F : ℕ → Set Configuration} (hF : ∀ j, IsCompact (F j))
    (hPath : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, CanonicalRationalPathGood F ω))
    (hP : HasRationalFormMarginals hcl (canonicalRationalPathKernel hF (rationalMarkovKernel K hCK)))
    (f : ℕ → Configuration → ℝ) (hf : ∀ n, Continuous (f n))
    (hf01 : ∀ n θ, f n θ ∈ Icc (0 : ℝ) 1) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂canonicalRationalPathKernel hF (rationalMarkovKernel K hCK) θ,
      ∀ r : ℚ≥0, ∀ n : ℕ, Continuous (fun t : Time =>
        onState (transition (canonicalRationalPathKernel hF (rationalMarkovKernel K hCK)) (rationalNNReal r) (f n))
          (ω.val t))) := by
  let L := rationalMarkovKernel K hCK
  let P := canonicalRationalPathKernel hF L
  obtain ⟨G, hG, hComp, hCont⟩ := exists_compact_nest_countable_rational_transition_continuous hcl hP f hf hf01
  have hContain := quasiEverywhere_rationalSkeleton_containment_of_compactNest hcl hN hNcap
    K hCK h0 hGood G hG hComp
  have hCanon := canonicalRationalPathKernel_quasiEverywhere_ae_nestContained hcl hF hG.2.1 L hPath hContain
  exact hCanon.mono fun θ hθ => hθ.mono fun ω hω r n =>
    hω.continuous_onState_comp (fun j => hCont j r n)

end
end CollisionNoncollision
end
