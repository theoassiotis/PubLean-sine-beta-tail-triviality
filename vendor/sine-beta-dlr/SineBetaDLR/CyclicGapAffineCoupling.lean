module

public import SineBetaDLR.CyclicGapAffinePotential
public import SineBetaDLR.CyclicGapSectorTransport
public import SineBetaDLR.AboveTangentCost

@[expose] public section

open Set Filter InformationTheory MeasureTheory
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Lifting a pair of laws supported on an embedded chart preserves KL.
The inverse is extended measurably outside the image, which is a null set
for both input laws. -/
theorem exists_measurable_pullback_of_supported_laws
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] [Nonempty E]
    {f : E → F} (hf : MeasurableEmbedding f)
    (μ : Measure E) [IsProbabilityMeasure μ] (ρ : Measure F) [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ x ∂ρ, x ∈ range f) :
    ∃ ρ' : ProbabilityMeasure E, ρ'.toMeasure.map f = ρ ∧
      klDiv ρ'.toMeasure μ = klDiv ρ (μ.map f) := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend (g := id) measurable_id
    (fun _ => inferInstance)
  have hρg : IsProbabilityMeasure (ρ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let ρ' : ProbabilityMeasure E := ⟨ρ.map g, hρg⟩
  have hρ' : ρ'.toMeasure.map f = ρ := by
    change (ρ.map g).map f = ρ
    rw [Measure.map_map hf.measurable hg]
    refine Eq.trans ?_ (Measure.map_id (μ := ρ))
    apply Measure.map_congr
    filter_upwards [hsupp] with x hx
    obtain ⟨y, rfl⟩ := hx
    change f ((g ∘ f) y) = f y
    rw [hgf, id_eq]
  refine ⟨ρ', hρ', le_antisymm ?_ ?_⟩
  · have hKL := klDiv_map_le ρ (μ.map f) hg
    rw [Measure.map_map hg hf.measurable, hgf, Measure.map_id] at hKL
    exact hKL
  · rw [← hρ']
    exact klDiv_map_le _ _ hf.measurable

/-- A coupling on the open affine simplex pushes forward to the exact
coupling on gap vectors. The above-tangent cost is unchanged. -/
theorem exists_cyclicGapBregmanCoupling_of_affine {n : ℕ} [NeZero n]
    (β : ℝ) {μ ρ : ProbabilityMeasure (gapTangentSpace n)}
    (hμU : ∀ᵐ x ∂μ.toMeasure, x ∈ affinePositiveGapSimplex n)
    (hρU : ∀ᵐ y ∂ρ.toMeasure, y ∈ affinePositiveGapSimplex n)
    {π : ProbabilityMeasure (gapTangentSpace n × gapTangentSpace n)}
    (hFst : π.map Prod.fst = μ) (hSnd : π.map Prod.snd = ρ) {H : ℝ≥0∞}
    (hCost : (∫⁻ p, ENNReal.ofReal (((affinePositiveGapSimplex n) ×ˢ (affinePositiveGapSimplex n)).indicator
      (aboveTangentCost (affineGapEnergy β)) p) ∂π.toMeasure) ≤ H) :
    ∃ π' : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure π' ∧
      π'.fst = μ.toMeasure.map (gapAffine n) ∧ π'.snd = ρ.toMeasure.map (gapAffine n) ∧
      CyclicGapBregmanCouplingBound β π' H := by
  let f := gapAffine n
  let F := Prod.map f f
  have hf := measurableEmbedding_gapAffine n
  have hF : MeasurableEmbedding F := hf.prodMap hf
  let π' := π.toMeasure.map F
  have hπ' : IsProbabilityMeasure π' :=
    (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).2 inferInstance
  have hfst : π.toMeasure.map Prod.fst = μ.toMeasure := congrArg ProbabilityMeasure.toMeasure hFst
  have hsnd : π.toMeasure.map Prod.snd = ρ.toMeasure := congrArg ProbabilityMeasure.toMeasure hSnd
  refine ⟨π', hπ', ?_, ?_, ?_⟩
  · change (π.toMeasure.map F).map Prod.fst = μ.toMeasure.map f
    rw [Measure.map_map measurable_fst hF.measurable, ← hfst,
      Measure.map_map hf.measurable measurable_fst]
    rfl
  · change (π.toMeasure.map F).map Prod.snd = ρ.toMeasure.map f
    rw [Measure.map_map measurable_snd hF.measurable, ← hsnd,
      Measure.map_map hf.measurable measurable_snd]
    rfl
  have hU₁ : ∀ᵐ p ∂π.toMeasure, p.1 ∈ affinePositiveGapSimplex n :=
    ae_of_ae_map measurable_fst.aemeasurable (by simpa only [hfst] using hμU)
  have hU₂ : ∀ᵐ p ∂π.toMeasure, p.2 ∈ affinePositiveGapSimplex n :=
    ae_of_ae_map measurable_snd.aemeasurable (by simpa only [hsnd] using hρU)
  unfold CyclicGapBregmanCouplingBound
  change (∫⁻ p, ENNReal.ofReal (cyclicGapEnergyBregman β p.1 p.2) ∂π.toMeasure.map F) ≤ H
  rw [hF.lintegral_map]
  refine (lintegral_congr_ae ?_).trans_le hCost
  filter_upwards [hU₁, hU₂] with p hp hq
  rw [indicator_of_mem (show p ∈ affinePositiveGapSimplex n ×ˢ affinePositiveGapSimplex n from ⟨hp, hq⟩)]
  congr 1
  exact (affineGapEnergyBregman_eq_cyclicGapEnergyBregman β hp p.2).symm

end
end SineBetaDLR
end
