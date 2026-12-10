import SineBetaTailTriviality
import TailComparator.Solution
import SineBetaDLR.ConfigurationBorel

open MeasureTheory
open scoped ENNReal NNReal

namespace SineBetaTailTriviality.Verification

open SineBetaDLR

example : (inferInstance : MeasurableSpace Configuration) =
    @borel Configuration Configuration.vagueTopology :=
  Configuration.measurableSpace_eq_borel_vagueTopology

example : tailSigma ≤ (inferInstance : MeasurableSpace Configuration) :=
  (iInf_le (fun r : {r : ℝ // 0 < r} => exteriorSigma (Set.Icc (-r.val) r.val))
    ⟨1, zero_lt_one⟩).trans (exteriorSigma_le _)

example : SineBetaTailTriviality.theorem_1_1 =
    (∀ (β : ℝ) (hβ : 0 < β) (A : Set Configuration),
      @MeasurableSet Configuration tailSigma A →
      ((sineBetaLaw β hβ : PointProcess) : Measure Configuration) A = 0 ∨
      ((sineBetaLaw β hβ : PointProcess) : Measure Configuration) A = 1) := rfl

example : proposition_3_2 =
    (∀ (β : ℝ) (hβ : 0 < β) (A : Set Configuration),
      @MeasurableSet Configuration tailSigma A → ∀ a : ℝ,
      (translate a ⁻¹' A) =ᵐ[(sineBetaLaw β hβ : Measure Configuration)] A) := rfl

example : corollary_1_2 =
    (∀ (β : ℝ) (hβ : 0 < β),
      Nonempty (PaperGibbsSpecification β (sineBetaLaw β hβ)) ∧
      ∀ Γ : PaperGibbsSpecification β (sineBetaLaw β hβ),
        IsFixedKernelGibbs Γ (sineBetaLaw β hβ) ∧
        ∀ (ν₁ ν₂ : PointProcess) (a : ℝ≥0), 0 < a → a < 1 →
          IsFixedKernelGibbs Γ ν₁ → IsFixedKernelGibbs Γ ν₂ →
          (sineBetaLaw β hβ : Measure Configuration) =
            a • (ν₁ : Measure Configuration) + (1 - a) • (ν₂ : Measure Configuration) →
          ν₁ = sineBetaLaw β hβ ∧ ν₂ = sineBetaLaw β hβ) := rfl

example : corollary_1_3 =
    (∀ (β : ℝ) (hβ : 0 < β),
      Nonempty (PaperSemigroup (sineBetaLaw β hβ)) ∧
      FormIrreducible (sineBetaLaw β hβ) ∧
      ∀ T : PaperSemigroup (sineBetaLaw β hβ), L2Ergodic T) := rfl

example : corollary_1_4 =
    (∀ (β : ℝ) (hβ : 0 < β),
      Nonempty (PaperDiffusion (sineBetaLaw β hβ)) ∧
      ∀ X : PaperDiffusion (sineBetaLaw β hβ),
        (β < 1 → capacity (sineBetaLaw β hβ)
          {γ | ¬ (γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w < ⊤} = 1)} = 0) ∧
        (1 ≤ β → capacity (sineBetaLaw β hβ)
          {γ | ¬ (γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w = ⊤} = 1)} = 0)) := rfl

#print axioms SineBetaTailTriviality.theorem_1_1
#print axioms SineBetaTailTriviality.proposition_3_2
#print axioms SineBetaTailTriviality.corollary_1_2
#print axioms SineBetaTailTriviality.corollary_1_3
#print axioms SineBetaTailTriviality.corollary_1_4

end SineBetaTailTriviality.Verification

#print axioms TailComparator.tail_triviality_dlr
#print axioms TailComparator.tail_triviality_correlation
#print axioms TailComparator.gibbs_extremality
#print axioms TailComparator.diffusion_ergodicity
#print axioms TailComparator.collision_dichotomy
#print axioms TailComparator.symmetric_entropy
#print axioms TailComparator.cutoff_norms
#print axioms TailComparator.localized_entropy_bound
#print axioms TailComparator.compact_tail_invariance
#print axioms TailComparator.tail_translation_invariance
