import SineBetaTailTriviality

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TailComparator

open SineBetaDLR SineBetaTailTriviality

theorem tail_triviality_dlr (β : ℝ) (hβ : 0 < β) (A : Set Configuration)
    (hA : @MeasurableSet Configuration tailSigma A) :
    let μ := (sineBetaLaw β hβ : Measure Configuration)
    μ A = 0 ∨ μ A = 1 := by
  exact SineBetaTailTriviality.theorem_1_1_proof β hβ A hA

theorem tail_triviality_correlation (β : ℝ) (hβ : 0 < β) (A : Set Configuration)
    (hA : @MeasurableSet Configuration tailSigma A) :
    let μ := (sineBetaLaw β hβ : Measure Configuration)
    μ A = 0 ∨ μ A = 1 := by
  exact theorem_1_1_correlation_proof β hβ A hA

theorem gibbs_extremality (β : ℝ) (hβ : 0 < β) :
    let P := sineBetaLaw β hβ
    Nonempty (PaperGibbsSpecification β P) ∧
    ∀ Γ : PaperGibbsSpecification β P, IsFixedKernelGibbs Γ P ∧
      ∀ (ν₁ ν₂ : PointProcess) (a : ℝ≥0), 0 < a → a < 1 →
        IsFixedKernelGibbs Γ ν₁ → IsFixedKernelGibbs Γ ν₂ →
        (P : Measure Configuration) =
          a • (ν₁ : Measure Configuration) + (1 - a) • (ν₂ : Measure Configuration) →
        ν₁ = P ∧ ν₂ = P := by
  exact corollary_1_2_proof β hβ

theorem diffusion_ergodicity (β : ℝ) (hβ : 0 < β) :
    let P := sineBetaLaw β hβ
    let μ := (P : Measure Configuration)
    Nonempty (PaperSemigroup P) ∧
    (∀ f : L2 P, ClosedEnergyGraph P f 0 → ∃ c : ℝ, f = Lp.const 2 μ c) ∧
    ∀ (T : PaperSemigroup P) (f : L2 P),
      Tendsto (fun t => T.apply t f) atTop (𝓝 (Lp.const 2 μ (∫ γ, f γ ∂μ))) := by
  exact corollary_1_3_proof β hβ

theorem collision_dichotomy (β : ℝ) (hβ : 0 < β) :
    let P := sineBetaLaw β hβ
    Nonempty (PaperDiffusion P) ∧
    ∀ X : PaperDiffusion P,
      (β < 1 → capacity P
        {γ | ¬ (γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w < ⊤} = 1)} = 0) ∧
      (1 ≤ β → capacity P
        {γ | ¬ (γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w = ⊤} = 1)} = 0) := by
  exact corollary_1_4_proof β hβ

theorem symmetric_entropy (β : ℝ) (hβ : 0 < β) :
    let P := sineBetaLaw β hβ
    let μ := (P : Measure Configuration)
    ∃ ρ : ℝ × ℝ → ℝ≥0∞, Measurable ρ ∧
      meanSimpleOrderedPairs P = (volume : Measure (ℝ × ℝ)).withDensity ρ ∧
      essSup ρ volume < ⊤ ∧
      ∀ (φ : ℝ → ℝ) (K : ℝ≥0) (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ)
        (a : ℝ) (ha : |a| * (leastLipschitzBound φ : ℝ) < 1),
        let D := CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK
        let hD : |a| * (D.lip : ℝ) < 1 := ha
        let TPos := localizedDeformation D a hD
        let TNeg := localizedDeformation D (-a) (by simpa only [abs_neg] using hD)
        let E := klDiv (μ.map TPos) μ + klDiv (μ.map TNeg) μ
        E =
            (∫⁻ x, ENNReal.ofReal (-Real.log (1 - (a * deriv φ x) ^ 2))) +
            ENNReal.ofReal (β / 2) * ∫⁻ z : ℝ × ℝ,
              ρ z * ENNReal.ofReal (-Real.log
                (1 - (a * ((φ z.1 - φ z.2) / (z.1 - z.2))) ^ 2)) ∧
        E < ⊤ ∧
        E ≤ ENNReal.ofReal (a ^ 2 / (1 - (|a| * (leastLipschitzBound φ : ℝ)) ^ 2)) *
          ((∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) +
            ENNReal.ofReal (β / 2) * (essSup ρ volume * halfSobolevEnergy φ)) := by
  dsimp only
  obtain ⟨ρ, M, hρ, hM, hBound, hMeasure⟩ := (sineBeta_boundedTwoPointDensity β hβ).2
  refine ⟨ρ, hρ, hMeasure, (essSup_le_of_ae_le M hBound).trans_lt hM, ?_⟩
  intro φ K hφ hK a ha
  let D := CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK
  have h := lemma_2_1 β hβ D a ha
  change deformationEntropy (sineBetaLaw β hβ) D a ha = _ ∧
    deformationEntropy (sineBetaLaw β hβ) D a ha < ⊤ ∧
    deformationEntropy (sineBetaLaw β hβ) D a ha ≤ _
  refine ⟨?_, h.2.1, ?_⟩
  · rw [h.1, hMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hρ (measurable_deformationPairCost D a)]
    rfl
  · apply lemma_2_1_leastLipschitzBound β hβ φ hφ hK a ha
    rw [hMeasure, ← withDensity_const]
    exact withDensity_mono (ENNReal.ae_le_essSup ρ)

theorem cutoff_norms (R : ℝ) (hR : 1 ≤ R) :
    halfSobolevEnergy (cutoff R) = halfSobolevEnergy unitCutoff ∧
    (∫ x, deriv (cutoff R) x ^ 2) = 2 / R ∧
    ∀ K : ℝ≥0, LipschitzWith K (cutoff R) ↔ 1 / R ≤ (K : ℝ) := by
  exact lemma_2_2 R hR

theorem localized_entropy_bound (β : ℝ) (hβ : 0 < β) (a : ℝ) :
    let μ := (sineBetaLaw β hβ : Measure Configuration)
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (R : ℝ) (hR : |a| < R), max 1 (2 * |a|) ≤ R →
        klDiv (μ.map (localizedShift R a hR)) μ +
          klDiv (μ.map (localizedShift R (-a) ((abs_neg a).trans_lt hR))) μ ≤ C := by
  exact proposition_2_3 β hβ a

theorem compact_tail_invariance {A : Set Configuration}
    (hA : @MeasurableSet Configuration tailSigma A)
    (e : ℝ ≃ₜ ℝ) {K : Set ℝ} (hK : IsCompact K) (hfix : ∀ x ∉ K, e x = x) :
    configurationPush e ⁻¹' A = A := by
  exact lemma_3_1 hA e hK hfix

theorem tail_translation_invariance (β : ℝ) (hβ : 0 < β) (A : Set Configuration)
    (hA : @MeasurableSet Configuration tailSigma A) (a : ℝ) :
    (translate a ⁻¹' A) =ᵐ[(sineBetaLaw β hβ : Measure Configuration)] A := by
  exact proposition_3_2_proof β hβ A hA a

end TailComparator
