module

public import SineBetaDLR.CyclicGapAffineCoupling
public import SineBetaDLR.CompactDomainTransport
public import SineBetaDLR.SectorGapEntropy

@[expose] public section

open Set Filter InformationTheory MeasureTheory
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Once the actual circular gap law is identified with (70), the compact
Moreau argument yields (75) from the finite-potential transport theorem. -/
theorem circularGapBregmanTransport_of_finitePotential {β : ℝ} (hβ : 0 < β)
    (hTransport : ∀ n : ℕ, 3 ≤ n → FinitePotentialAboveTangent (gapTangentSpace n))
    (hGibbs : ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      circularCyclicGapLaw β n = (affineGapGibbsLaw β n).map (gapAffine n)) :
    CircularGapBregmanTransport β := by
  intro n _ hn ρ hρ hAC hKL
  let U := affinePositiveGapSimplex n
  let μ : ProbabilityMeasure (gapTangentSpace n) := ⟨affineGapGibbsLaw β n,
    affineGapGibbsLaw_isProbability hβ.le⟩
  have hμMap : μ.toMeasure.map (gapAffine n) = circularCyclicGapLaw β n :=
    (hGibbs n hn).symm
  have hμU : ∀ᵐ z ∂μ.toMeasure, z ∈ U :=
    ae_affineGapGibbsLaw_mem_positive β
  have hμR : ∀ᵐ x ∂circularCyclicGapLaw β n, x ∈ range (gapAffine n) := by
    rw [← hμMap]
    exact ae_map_mem_range (measurableEmbedding_gapAffine n).measurableSet_range
      (measurableEmbedding_gapAffine n).measurable.aemeasurable
  have hρR := hAC.ae_le hμR
  let _ := hρ
  obtain ⟨ρ', hρMap, hKLEq⟩ := exists_measurable_pullback_of_supported_laws
    (measurableEmbedding_gapAffine n) μ.toMeasure ρ hρR
  rw [hμMap] at hKLEq
  have hKL' : klDiv ρ'.toMeasure μ.toMeasure ≠ ⊤ := hKLEq ▸ hKL.ne
  let _ : IsFiniteMeasure ((volume : Measure (gapTangentSpace n)).restrict U) :=
    isFiniteMeasure_restrict.mpr (volume_affinePositiveGapSimplex_lt_top n).ne
  let _ : NeZero (volume U) := ⟨volume_affinePositiveGapSimplex_ne_zero n⟩
  have hP := compactDomainPotential_affineGapEnergy (n := n) (by omega) hβ
  obtain ⟨π, hFst, hSnd, hCost⟩ := hP.aboveTangent_of_finitePotential (hTransport n hn)
    (isOpen_affinePositiveGapSimplex n) (convexOn_affineGapEnergyExtended_toReal hβ.le)
    (contDiffOn_affineGapEnergy (r := 1) β) (measurable_affineGapEnergy β)
    (fun _ h => affineGapEnergyExtended_of_mem β h)
    (fun _ h => affineGapEnergyExtended_of_notMem β h) μ ρ' rfl hKL'
  have hρU : ∀ᵐ z ∂ρ'.toMeasure, z ∈ U :=
    (klDiv_ne_top_iff.mp hKL').1.ae_le hμU
  obtain ⟨π', hπ', hπFst, hπSnd, hπCost⟩ :=
    exists_cyclicGapBregmanCoupling_of_affine β hμU hρU hFst hSnd hCost
  rw [hμMap] at hπFst
  rw [hρMap] at hπSnd
  rw [hKLEq] at hπCost
  exact ⟨π', hπ', hπFst, hπSnd, hπCost⟩

end
end SineBetaDLR
end
