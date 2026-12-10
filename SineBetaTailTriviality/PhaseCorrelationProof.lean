module

public import SineBetaTailTriviality.CorrelationProof
public import SineBetaTailTriviality.PhaseDriverGrid
public import SineBetaTailTriviality.PhaseEndpointApproximation
public import SineBetaTailTriviality.PhaseEndpointRawTransfer
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace SineBetaTailTriviality

open SineBetaDLR SineBetaMom

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The native phases have the finite-window weak decoupling required for
the correlation branch. This uses the negative-entrance phase model directly. -/
theorem native_phaseEndpointWindowDecoupling {P : PhaseModel} {β : ℝ} (hβ : 0 < β)
    (hP : IsPhaseModel P β 0) : PhaseEndpointWindowDecoupling P := by
  let : IsProbabilityMeasure P.law := hP.1
  apply phaseEndpointWindowDecoupling_of_driverTests hβ hP
  intro a ha n hn G
  let t := phaseEulerUniformGrid a 0 n
  have ht : Monotone t := monotone_phaseEulerUniformGrid ha n
  have hEnd : t n = 0 := phaseEulerUniformGrid_last a 0 hn
  let H (r : ℝ) (ω : P.Sample) : PhaseEndpointEulerDriverSpace n :=
    ((P.phase r (t n) ω : AddCircle (2 * Real.pi)),
      phaseOriginalGrid P t n ω, phaseRotatedGrid hP.2.1 hP.2.2.1 t ht n r ω)
  have hH (r : ℝ) : H r = nativePhaseEulerDriverCoordinates hP.2.1 hP.2.2.1 ha n r := by
    funext ω
    dsimp only [H]
    rw [hEnd]
    rfl
  have hTarget :
      ↑((phaseHaarProbability (T := 2 * Real.pi)).prod
        ((phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n))) =
        phaseEndpointEulerProductDriverLaw P P a 0 n := by
    change (phaseHaarProbability (T := 2 * Real.pi) : Measure (AddCircle (2 * Real.pi))).prod
      ((P.law.map (phaseOriginalGrid P t n)).prod (P.law.map (phaseOriginalGrid P t n))) = _
    rw [← terminalCircleHaar_eq_phaseHaar]
    rfl
  have hWeak := tendsto_phase_driver_grid_haar_prod hP.2.1 hβ hP.2.2.1 t ht n
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) G
  change Tendsto (fun r => ∫ z, G z ∂P.law.map (H r)) atTop
    (𝓝 (∫ z, G z ∂↑((phaseHaarProbability (T := 2 * Real.pi)).prod
      ((phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n))))) at hTest
  simp_rw [hH, integral_map (measurable_nativePhaseEulerDriverCoordinates
    hP.2.1 hP.2.2.1 ha n _).aemeasurable G.continuous.aestronglyMeasurable, hTarget] at hTest
  exact hTest

/-- The fixed-family count cluster limit on the actual intensity-one Sineβ law. -/
theorem sineBeta_countClusterDecay (β : ℝ) (hβ : 0 < β) :
    CountClusterDecay (sineBetaLaw β hβ) := by
  let P := sineBetaRawPhaseModel β hβ
  have hP : IsPhaseModel P β 0 := isSineBetaRawPhaseModel β hβ
  have hAtoms := rawJointCountAtomConvergence_of_phaseEndpointWindowDecoupling hP hβ
    (native_phaseEndpointWindowDecoupling hβ hP)
  exact countClusterDecay_of_raw_joint_count_atoms
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
    (sineBeta_localCountExponentialMoment β hβ) (2 * Real.pi) (by positivity)
    (sineBeta_raw_jointCountAtomDecay_of_phase β hβ P hP hAtoms)

/-- Theorem 1.1 through the source's correlation-decay branch and Proposition 3.2. -/
theorem theorem_1_1_correlation_proof : theorem_1_1 :=
  theorem_1_1_correlation_of_count_cluster sineBeta_countClusterDecay

private theorem l2Translate_neg_apply {P : PointProcess} (h : IsStationary P)
    (t : ℝ) (g : L2 P) : l2Translate h t (l2Translate h (-t) g) = g := by
  let μ := (P : Measure Configuration)
  have hmp (s : ℝ) : MeasurePreserving (Configuration.translate s) μ μ :=
    ⟨Configuration.measurable_translate s, h s⟩
  change Lp.compMeasurePreserving _ (hmp (-(-t)))
    (Lp.compMeasurePreserving _ (hmp (-(-(-t)))) g) = g
  simp only [neg_neg]
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : Configuration.translate (-t) ∘ Configuration.translate t = id := by
    funext γ
    simp [Function.comp_apply, Configuration.translate_translate, Configuration.translate_zero]
  simp only [he, Lp.compMeasurePreserving_id_apply]

/-- The two-sided real L² correlation limit on p. 17 of arXiv:2610.10849v1. -/
theorem sineBeta_l2_mixing (β : ℝ) (hβ : 0 < β) (f g : L2 (sineBetaLaw β hβ)) :
    let h : IsStationary (sineBetaLaw β hβ) := (isSineBeta_nativeHuaPickrell β hβ).isStationary hβ
    Tendsto (fun t : ℝ => inner ℝ f (l2Translate h t g)) atTop
      (𝓝 (l2Mean f * l2Mean g)) ∧
    Tendsto (fun t : ℝ => inner ℝ f (l2Translate h t g)) atBot
      (𝓝 (l2Mean f * l2Mean g)) := by
  dsimp only
  let h : IsStationary (sineBetaLaw β hβ) := (isSineBeta_nativeHuaPickrell β hβ).isStationary hβ
  have hMoment := sineBeta_localCountExponentialMoment β hβ
  have hDense := countPolynomialL2Dense_of_simple hMoment
    (canonicalDLR_nativeHuaPickrell β hβ).ae_simple
  have hMix := l2_mixing_of_countPolynomial_dense h hMoment (sineBeta_countClusterDecay β hβ) hDense
  refine ⟨hMix f g, ?_⟩
  have hReverse := (hMix g f).comp (tendsto_neg_atBot_atTop (G := ℝ))
  change Tendsto (fun t : ℝ => inner ℝ g (l2Translate h (-t) f)) atBot
    (𝓝 (l2Mean g * l2Mean f)) at hReverse
  rw [mul_comm (l2Mean g) (l2Mean f)] at hReverse
  apply hReverse.congr'
  filter_upwards with t
  change inner ℝ g (l2Translate h (-t) f) = inner ℝ f (l2Translate h t g)
  rw [← (l2Translate h t).inner_map_map g (l2Translate h (-t) f),
    l2Translate_neg_apply, real_inner_comm]
end SineBetaTailTriviality

end
