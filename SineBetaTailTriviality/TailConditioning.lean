module

public import SineBetaTailTriviality.TailInvariance
public import SineBetaTailTriviality.Statements
public import SineBetaDLR.MainTheorem
public import SineBetaDLR.ExteriorConditional
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Normalized restriction to a positive-probability event. -/
noncomputable def conditionOn (P : PointProcess) (A : Set Configuration)
    (hA : (P : Measure Configuration) A ≠ 0) : PointProcess :=
  ⟨cond (P : Measure Configuration) A, cond_isProbabilityMeasure hA⟩

private theorem measurableSet_of_tail {A : Set Configuration}
    (hA : @MeasurableSet Configuration tailSigma A) : MeasurableSet A :=
  ((tailSigma_le_exterior (B := (∅ : Set ℝ)) Bornology.isBounded_empty).trans
    (exteriorSigma_le _)) _ hA

theorem isStationary_conditionOn_tail {P : PointProcess} (hP : IsStationary P)
    (hInv : TailTranslationInvariant P) {A : Set Configuration}
    (hA : @MeasurableSet Configuration tailSigma A) (hp : (P : Measure Configuration) A ≠ 0) :
    IsStationary (conditionOn P A hp) := by
  intro t
  let μ := (P : Measure Configuration)
  let τ := Configuration.translate t
  have hτ : Measurable τ := Configuration.measurable_translate t
  have hAm := measurableSet_of_tail hA
  have hAeq : τ ⁻¹' A =ᵐ[μ] A := by
    simpa only [τ, translate, neg_neg] using hInv A hA (-t)
  ext B hB
  change (cond μ A).map τ B = cond μ A B
  rw [Measure.map_apply hτ hB, cond_apply hAm, cond_apply hAm]
  congr 1
  calc
    μ (A ∩ τ ⁻¹' B) = μ (τ ⁻¹' (A ∩ B)) := by
      rw [preimage_inter]
      exact measure_congr (hAeq.symm.inter (EventuallyEq.rfl : τ ⁻¹' B =ᵐ[μ] τ ⁻¹' B))
    _ = μ (A ∩ B) := by
      rw [← Measure.map_apply hτ (hAm.inter hB)]
      exact congrArg (fun m : Measure Configuration => m (A ∩ B)) (hP t)

private theorem tail_mem_glue_iff {A : Set Configuration}
    (hA : @MeasurableSet Configuration tailSigma A) (Λ : Window)
    {η γ : Configuration} (hη : η ∈ Configuration.Inside Λ.carrier) :
    η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl) ∈ A ↔ γ ∈ A := by
  have hext : @MeasurableSet Configuration (exteriorSigma Λ.carrier) A :=
    tailSigma_le_exterior Λ.bounded _ hA
  rw [exteriorSigma_eq_comap_restrict Λ.measurable, MeasurableSpace.measurableSet_comap] at hext
  obtain ⟨B, _, rfl⟩ := hext
  change (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).restrict
    Λ.carrierᶜ Λ.measurable.compl ∈ B ↔ γ.restrict Λ.carrierᶜ Λ.measurable.compl ∈ B
  rw [Configuration.restrict_compl_glue Λ.measurable η γ hη]

/-- Restrict the canonical DLR identity by a tail event. The same interior
kernels and the same count sector apply under the conditioned law. -/
theorem canonicalDLR_conditionOn_tail {β : ℝ} {P : PointProcess} (hP : CanonicalDLR β P)
    {A : Set Configuration} (hA : @MeasurableSet Configuration tailSigma A)
    (hp : (P : Measure Configuration) A ≠ 0) : CanonicalDLR β (conditionOn P A hp) := by
  classical
  let μ := (P : Measure Configuration)
  let ν := cond μ A
  have hac : ν ≪ μ := cond_absolutelyContinuous
  have hAm := measurableSet_of_tail hA
  refine ⟨hP.1, fun Λ => ?_⟩
  obtain ⟨D, K, hDu, hD, hK, hmK, hG, hIdentity⟩ := hP.2 Λ
  refine ⟨D, K, hDu, hD.filter_mono hac.ae_le, hK, ?_, hG, ?_⟩
  · intro B hB S hS
    have hOld := hmK B hB
    obtain ⟨T, hT, hEq⟩ := hOld hS
    exact ⟨T, hT, hEq.filter_mono hac.ae_le⟩
  · intro F hFm hFb
    have hFAb : Bornology.IsBounded (range (A.indicator F)) := by
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hFb
      refine isBounded_iff_forall_norm_le.mpr ⟨max 0 B, ?_⟩
      rintro _ ⟨γ, rfl⟩
      by_cases hγ : γ ∈ A
      · rw [indicator_of_mem hγ]
        exact (hB _ (mem_range_self γ)).trans (le_max_right _ _)
      · simp [hγ]
    have hGlue (γ : Configuration) : ∀ᵐ η ∂K γ, η ∈ Configuration.Inside Λ.carrier := by
      rw [ae_iff]
      exact (hK γ).2
    let avg : Configuration → ℝ := fun γ =>
      ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ
    have hInserted (γ : Configuration) :
        (∫ η, A.indicator F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ) =
          A.indicator avg γ := by
      by_cases hγ : γ ∈ A
      · rw [indicator_of_mem hγ]
        apply integral_congr_ae
        filter_upwards [hGlue γ] with η hη
        exact indicator_of_mem ((tail_mem_glue_iff hA Λ hη).2 hγ) F
      · rw [indicator_of_notMem hγ, ← integral_zero (μ := K γ) (G := ℝ)]
        apply integral_congr_ae
        filter_upwards [hGlue γ] with η hη
        exact indicator_of_notMem ((tail_mem_glue_iff hA Λ hη).not.2 hγ) F
    change (∫ γ, F γ ∂ν) = ∫ γ, avg γ ∂ν
    simp only [ν, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hAm]
    rw [hIdentity (A.indicator F) (hFm.indicator hAm) hFAb]
    exact congrArg _ (integral_congr_ae (ae_of_all μ hInserted))

/-- The nonnegative shifted energy in equation (25) remains integrable after
normalizing the restriction to a positive-probability event. -/
theorem processEnergy_conditionOn_lt_top {P : PointProcess} {q : ℝ} (hq : 1 ≤ q)
    (hq₂ : q < 2) (hP : processEnergy q P < ⊤)
    {A : Set Configuration} (hp : (P : Measure Configuration) A ≠ 0) :
    processEnergy q (conditionOn P A hp) < ⊤ := by
  let μ := (P : Measure Configuration)
  let Q := conditionOn P A hp
  let B := electricCutoffLowerBound 4
  have hb := pointEnergy_ge_electricCutoffLowerBound hq hq₂
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hμm := aemeasurable_pointEnergy q hq hq₂ μ
  have hQm := aemeasurable_pointEnergy q hq hq₂ (Q : Measure Configuration)
  have hE := (processEnergy_lt_top_iff_shifted_lintegral_lt_top q P B hμm hb).1 hP
  apply (processEnergy_lt_top_iff_shifted_lintegral_lt_top q Q B hQm hb).2
  change (∫⁻ γ, (pointEnergy q γ - (B : EReal)).toENNReal ∂cond μ A) < ⊤
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  apply ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hp))
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hE

/-- The first proof of Theorem 1.1 after the shared translation-invariance step. -/
theorem theorem_1_1_of_proposition_3_2 (hTranslate : proposition_3_2) :
    SineBetaTailTriviality.theorem_1_1 := by
  intro β hβ A hA
  let P := sineBetaLaw β hβ
  have hS := isSineBeta_nativeHuaPickrell β hβ
  by_cases hp : (P : Measure Configuration) A = 0
  · exact Or.inl hp
  right
  let Q := conditionOn P A hp
  have hq : (1 : ℝ) < 3 / 2 := by norm_num
  have hq₂ : (3 / 2 : ℝ) < 2 := by norm_num
  have hSol : IsSolution (3 / 2) β Q :=
    ⟨isStationary_conditionOn_tail (hS.isStationary hβ) (hTranslate β hβ) hA hp,
      processEnergy_conditionOn_lt_top hq.le hq₂ (hS.processEnergy_lt_top hβ hq.le hq₂) hp,
      canonicalDLR_conditionOn_tail (hS.canonicalDLR hβ) hA hp⟩
  have hQP : Q = P :=
    SineBetaDLR.theorem_1_1_identification _ _ hq hq₂ hβ _ _ hS hSol
  have hQA : (Q : Measure Configuration) A = 1 :=
    cond_apply_self hp (measure_ne_top (P : Measure Configuration) A)
  simpa only [hQP] using hQA

/-- The first proof of Theorem 1.1 using the precise uniform bound of Proposition 2.3. -/
theorem theorem_1_1_of_uniformLocalizedEntropyBound
    (hEntropy : ∀ (β : ℝ) (hβ : 0 < β), UniformLocalizedEntropyBound (sineBetaLaw β hβ)) :
    SineBetaTailTriviality.theorem_1_1 :=
  theorem_1_1_of_proposition_3_2 (proposition_3_2_of_uniformLocalizedEntropyBound hEntropy)

end SineBetaTailTriviality

end
