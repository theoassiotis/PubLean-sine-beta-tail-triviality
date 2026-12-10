module

public import SineBetaMom.PhaseNoiseIsometry
public import SineBetaMom.BrownianWeightedIntegralUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The scalar integral of a predictable planar coefficient, approximated
by its two-coordinate uniform left sum. -/
def brownianAdaptedUniformSum (P : PhaseModel) (F : ℝ → P.Sample → ℝ × ℝ)
    (a b : ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range n,
    ((F (phaseEulerUniformGrid a b n i) ω).1 *
      (noiseIncrement P (phaseEulerUniformGrid a b n i) (phaseEulerUniformGrid a b n (i+1)) ω).1 +
    (F (phaseEulerUniformGrid a b n i) ω).2 *
      (noiseIncrement P (phaseEulerUniformGrid a b n i) (phaseEulerUniformGrid a b n (i+1)) ω).2)

theorem brownianAdaptedUniformSum_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    MemLp (brownianAdaptedUniformSum P F a b n) 2 P.law := by
  have hL (t : ℝ) : MemLp (F t) 2 P.law :=
    MemLp.of_bound ((hF t).mono (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall (hBound t))
  exact memLp_finsetSum _ fun i _ ↦
    (adapted_noiseIncrement_sq hNoise
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ i))
      (hF _).fst (hF _).snd (hL _).fst (hL _).snd).1

theorem measurable_brownianAdaptedUniformSum_past {P : PhaseModel}
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    @Measurable _ _ (noisePast P b) _ (brownianAdaptedUniformSum P F a b n) := by
  unfold brownianAdaptedUniformSum
  apply Finset.measurable_sum
  intro i hi
  have hn : 0 < n := (Nat.zero_le i).trans_lt (Finset.mem_range.mp hi)
  have hleft := phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hi).le
  have hright := phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hi)
  have hm := (hF (phaseEulerUniformGrid a b n i)).mono (monotone_noisePast P hleft.2) le_rfl
  have hinc := measurable_noiseIncrement_past P
    (monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)) hright.2
  exact (hm.fst.mul hinc.fst).add (hm.snd.mul hinc.snd)

/-- Bounded, almost surely continuous coefficients have a uniform
mean-square modulus on each compact time interval. -/
theorem exists_brownianAdaptedCoefficient_L2_modulus
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : ℝ → Ω → ℝ × ℝ} (hF : ∀ t, Measurable (F t))
    {a b M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ F t ω) (Icc a b)) :
    ∀ ε > 0, ∃ d > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist s t < d →
      (∫ ω, ((F s ω).1-(F t ω).1)^2 + ((F s ω).2-(F t ω).2)^2 ∂μ) < ε := by
  let K := Icc a b
  let Q (x : K × K) (ω : Ω) :=
    ((F x.1 ω).1-(F x.2 ω).1)^2 + ((F x.1 ω).2-(F x.2 ω).2)^2
  have hQm (x : K × K) : AEStronglyMeasurable (Q x) μ :=
    (((hF x.1).fst.sub (hF x.2).fst).pow_const 2 |>.add
      (((hF x.1).snd.sub (hF x.2).snd).pow_const 2)).aestronglyMeasurable
  have hQbound (x : K × K) (ω : Ω) : ‖Q x ω‖ ≤ 8*M^2 := by
    have hA (s t : ℝ) : |(F s ω).1-(F t ω).1| ≤ 2*M :=
      (abs_sub _ _).trans (by
        have hs := (norm_fst_le (F s ω)).trans (hBound s ω)
        have ht := (norm_fst_le (F t ω)).trans (hBound t ω)
        simpa only [Real.norm_eq_abs, two_mul] using add_le_add hs ht)
    have hB (s t : ℝ) : |(F s ω).2-(F t ω).2| ≤ 2*M :=
      (abs_sub _ _).trans (by
        have hs := (norm_snd_le (F s ω)).trans (hBound s ω)
        have ht := (norm_snd_le (F t ω)).trans (hBound t ω)
        simpa only [Real.norm_eq_abs, two_mul] using add_le_add hs ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [Q]; positivity)]
    have h₁ := sq_le_sq.mpr ((hA x.1 x.2).trans (le_abs_self _))
    have h₂ := sq_le_sq.mpr ((hB x.1 x.2).trans (le_abs_self _))
    dsimp [Q]
    nlinarith
  have hQc : ∀ᵐ ω ∂μ, Continuous (fun x : K × K ↦ Q x ω) := by
    filter_upwards [hCont] with ω hω
    have hc : Continuous (fun t : K ↦ F t ω) :=
      continuousOn_iff_continuous_restrict.mp hω
    exact (((hc.comp continuous_fst).fst.sub (hc.comp continuous_snd).fst).pow 2).add
      (((hc.comp continuous_fst).snd.sub (hc.comp continuous_snd).snd).pow 2)
  have hInt : Continuous (fun x : K × K ↦ ∫ ω, Q x ω ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 8*M^2)
      (Eventually.of_forall hQm)
      (Eventually.of_forall fun y ↦ Eventually.of_forall (hQbound y)) (integrable_const _)
      (hQc.mono fun ω hω ↦ hω.continuousAt)
  intro ε hε
  obtain ⟨d, hd, hD⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hInt) ε hε
  refine ⟨d, hd, fun s hs t ht hst ↦ ?_⟩
  let ss : K × K := (⟨s,hs⟩,⟨s,hs⟩)
  let st : K × K := (⟨s,hs⟩,⟨t,ht⟩)
  have hdist : dist st ss < d := by
    simpa [st, ss, Prod.dist_eq, Subtype.dist_eq, dist_comm] using hst
  have h := hD hdist
  have h' : |∫ ω, ((F s ω).1-(F t ω).1)^2 + ((F s ω).2-(F t ω).2)^2 ∂μ| < ε := by
    simpa [Q, st, ss, Real.dist_eq] using h
  exact (le_abs_self _).trans_lt h'

end SineBetaMom

end
