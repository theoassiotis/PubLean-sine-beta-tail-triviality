module

public import SineBetaTailTriviality.ExteriorDLR
public import SineBetaTailTriviality.LocalizedEntropy
public import SineBetaTailTriviality.DeformationEntropy
public import SineBetaTailTriviality.CutoffDeformation

@[expose] public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Apply Lemma 2.1 to the rescaled cutoff of Lemma 2.2. -/
theorem sineBeta_localizedSymmetricEntropyIdentity (β : ℝ) (hβ : 0 < β) :
    LocalizedSymmetricEntropyIdentity β (sineBetaLaw β hβ) := by
  intro R a ha
  let P := sineBetaLaw β hβ
  have hI : UnitIntensity P := (isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ
  have hR := (abs_nonneg a).trans_lt ha
  let D := cutoffDeformation R hR
  have hDa : |a| * (D.lip : ℝ) < 1 := (cutoffDeformation_admissible_iff hR).2 ha
  have ha' := (abs_neg a).trans_lt ha
  have hDa' : |(-a)| * (D.lip : ℝ) < 1 := by simpa only [abs_neg] using hDa
  have hExact : deformationEntropy P D a hDa =
      ∫⁻ γ, configurationDeformationCost β D a γ ∂(P : Measure Configuration) := by
    rw [lintegral_configurationDeformationCost, intensityMeasure_eq_volume_of_unitIntensity hI]
    exact (lemma_2_1 β hβ D a hDa).1
  rw [← localizedDeformation_cutoff_eq hR ha hDa, ← localizedDeformation_cutoff_eq hR ha' hDa']
  change deformationEntropy P D a hDa = _
  rw [hExact, lintegral_configurationDeformationCost_cutoff_eq hI β R a hR]
  exact lintegral_configurationSymmetricCost β R a P

/-- Proposition 2.3 of arXiv:2610.10849v1. -/
theorem proposition_2_3 (β : ℝ) (hβ : 0 < β) :
    UniformLocalizedEntropyBound (sineBetaLaw β hβ) :=
  uniformLocalizedEntropyBound_of_symmetricIdentity
    ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ) (sineBeta_boundedTwoPointDensity β hβ)
    (sineBeta_localizedSymmetricEntropyIdentity β hβ)

/-- Proposition 3.2 of arXiv:2610.10849v1. -/
theorem proposition_3_2_proof : proposition_3_2 :=
  proposition_3_2_of_uniformLocalizedEntropyBound proposition_2_3

/-- Theorem 1.1, first proof, using DLR uniqueness as in v1 §3.2. -/
theorem theorem_1_1_proof : theorem_1_1 :=
  theorem_1_1_of_proposition_3_2 proposition_3_2_proof

/-- Corollary 1.2 for the full fixed-kernel Gibbs class. -/
theorem corollary_1_2_proof : corollary_1_2 := by
  apply corollary_1_2_of_theorem_1_1 theorem_1_1_proof
  intro β hβ
  obtain ⟨Γ, hΓ⟩ := sineBetaLaw_hasPaperDisintegration β hβ
  exact ⟨Γ, hΓ.isFixedKernelGibbs⟩

end SineBetaTailTriviality

end
