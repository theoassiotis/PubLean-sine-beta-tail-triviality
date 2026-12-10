module

public import CollisionNoncollision.RationalSkeletonTraceMoments
public import CollisionNoncollision.CoreCalculus
public import Mathlib.Data.NNRat.Encodable

/-! Identification of the zero-time right-state trace of the exact rational skeleton. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem integral_rationalMarkovKernel_coordinate (K : ℚ≥0 → Kernel Configuration Configuration)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (θ : Configuration) (q : ℚ≥0) {g : Configuration → ℝ} (hg : Measurable g) :
    (∫ ω, g (ω q) ∂rationalMarkovKernel K hK θ) = ∫ η, g η ∂K q θ := by
  rw [← rationalMarkovKernel_coordinate_law K hK θ q]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_apply q) hg.stronglyMeasurable).symm

/-- Every supplied almost-sure state limit at zero agrees with the original
deterministic initial configuration, quasi everywhere. The only kernel
agreement required is on the countable nonnegative rational skeleton. -/
theorem quasiEverywhere_rationalSkeleton_zero_trace {μ : Law} (hcl : Closable μ)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (hAgree : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ =>
      K q θ = properFormTransitionKernel hcl (q : ℝ≥0) θ))
    (q : ℕ → ℚ≥0) (hqpos : ∀ n, 0 < q n)
    (hq : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝 0))
    (Y : Configuration → (ℚ≥0 → Configuration) → Configuration)
    (hLimit : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ,
      Tendsto (fun n => ω (q n)) atTop (𝓝 (Y θ ω)))) :
    QuasiEverywhere μ (fun θ => Y θ =ᵐ[rationalMarkovKernel K hK θ] fun _ => θ) := by
  obtain ⟨g, hg, hSep⟩ := exists_countable_continuous_core_separating μ
  choose B hB using fun i => (g i).property.1.2.1
  have hB0 (i : ℕ) : 0 ≤ B i :=
    (abs_nonneg ((g i).val (Classical.choice inferInstance))).trans (hB i _)
  have hNormB (i : ℕ) (η : Configuration) : ‖(g i).val η‖ ≤ B i := by
    simpa only [Real.norm_eq_abs] using hB i η
  have hDom (i : ℕ) : ClosedDomain μ (g i).val := ⟨_, hasClosedEnergy_of_isCore (g i).property⟩
  have hDomSq (i : ℕ) : ClosedDomain μ (fun η => (g i).val η ^ 2) := by
    have h := hasClosedEnergy_of_isCore ((g i).property.mul (g i).property)
    have hFun : (g i).val * (g i).val = (fun η => (g i).val η ^ 2) := by
      funext η
      exact (pow_two ((g i).val η)).symm
    rw [← hFun]
    exact ⟨_, h⟩
  have hPair (i : ℕ) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => ∫ η, (g i).val η ∂properFormTransitionKernel hcl (q (ns n) : ℝ≥0) θ)
        atTop (𝓝 ((g i).val θ)) ∧
      Tendsto (fun n => ∫ η, (g i).val η ^ 2 ∂properFormTransitionKernel hcl (q (ns n) : ℝ≥0) θ)
        atTop (𝓝 ((g i).val θ ^ 2))) :=
    exists_strictMono_qe_properKernel_time_zero_tendsto_pair hcl (hg i) (hDom i)
      ((hg i).pow 2) (hDomSq i) (fun n => (q n : ℝ≥0))
      (fun n => NNRat.cast_pos.mpr (hqpos n)) hq
  choose ns hns hPair using hPair
  have hAllPairs := QuasiEverywhere.forall_countable hcl hPair
  have hAllAgree := QuasiEverywhere.forall_countable hcl hAgree
  apply ((QuasiEverywhere.and hcl hAllPairs hAllAgree).and hcl hLimit).mono
  intro θ hθ
  apply ae_stateLimit_eq_of_bounded_separating_moments
    (rationalMarkovKernel K hK θ) (fun n ω => ω (q n)) (fun n => measurable_pi_apply (q n))
    (Y θ) θ hθ.2 (fun i => (g i).val) hg B hB0 hNormB hSep
  intro i
  refine ⟨ns i, hns i, ?_, ?_⟩
  · have h := (hθ.1.1 i).1
    convert h using 1
    funext n
    rw [integral_rationalMarkovKernel_coordinate K hK θ (q (ns i n)) (hg i).measurable,
      hθ.1.2 (q (ns i n))]
  · have h := (hθ.1.1 i).2
    convert h using 1
    funext n
    have hm : Measurable (fun η => (g i).val η ^ 2) := ((hg i).pow 2).measurable
    rw [integral_rationalMarkovKernel_coordinate K hK θ (q (ns i n)) hm,
      hθ.1.2 (q (ns i n))]

end

end CollisionNoncollision

end
