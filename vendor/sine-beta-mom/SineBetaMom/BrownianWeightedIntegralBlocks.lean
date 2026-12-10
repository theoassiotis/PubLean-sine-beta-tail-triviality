module

public import SineBetaMom.BrownianWeightedIntegralFinite
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators NNReal

namespace SineBetaMom

/-- Summing independent centered Gaussian variables over disjoint blocks
gives a product of centered Gaussians with the blockwise sums of variances. -/
theorem hasLaw_blockSums_centeredGaussian {Ω ι J : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype J] [DecidableEq J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {v : ι → ℝ≥0} (hInd : iIndepFun X μ)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) μ) (block : ι → J) :
    HasLaw (fun ω j => ∑ i : {i // block i = j}, X i.val ω)
      (Measure.pi fun j => gaussianReal 0 (∑ i : {i // block i = j}, v i.val)) μ := by
  let K (j : J) := {i // block i = j}
  let Y (j : J) (ω : Ω) : K j → ℝ := fun i => X i.val ω
  let Z (ω : Ω) (i : Sigma K) : ℝ := X i.2.val ω
  let e := Equiv.sigmaFiberEquiv block
  have hZ : iIndepFun (fun (i : Sigma K) => X i.2.val) μ := hInd.precomp e.injective
  have hZM (i : Sigma K) : AEMeasurable (fun ω => Z ω i) μ := (hLaw i.2.val).aemeasurable
  have hZLaw : μ.map Z = infinitePi (fun i : Sigma K => μ.map (X i.2.val)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hZM).mp hZ
  let E := MeasurableEquiv.piCurry (fun (j : J) (_ : K j) => ℝ)
  have hM (j : J) : AEMeasurable (Y j) μ := AEMeasurable.of_eval fun i => (hLaw i.val).aemeasurable
  have hYC : (fun (ω : Ω) (j : J) => Y j ω) = E ∘ Z := rfl
  have hYrow (j : J) : μ.map (Y j) = infinitePi (fun i : K j => μ.map (X i.val)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun i : K j => (hLaw i.val).aemeasurable)).mp
      (hInd.precomp (show Function.Injective (Subtype.val : K j → ι) from Subtype.val_injective))
  have hY : iIndepFun Y μ := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hM).mpr
    rw [hYC, ← AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable
      (AEMeasurable.of_eval hZM), hZLaw]
    let P (j : J) (i : K j) := μ.map (X i.val)
    let (j : J) (i : K j) : IsProbabilityMeasure (P j i) :=
      (Measure.isProbabilityMeasure_map_iff (hLaw i.val).aemeasurable).2 inferInstance
    rw [show E = MeasurableEquiv.piCurry (fun (j : J) (_ : K j) => ℝ) from rfl,
      show (fun i : Sigma K => μ.map (X i.2.val)) = (fun i : Sigma K => P i.1 i.2) from rfl,
      infinitePi_map_piCurry P]
    congr 1
    funext j
    exact (hYrow j).symm
  let f (j : J) (x : K j → ℝ) := ∑ i, x i
  have hf (j : J) : Measurable (f j) := Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hI := hY.comp f hf
  have hLawBlock (j : J) :
      HasLaw (fun ω => f j (Y j ω)) (gaussianReal 0 (∑ i : K j, v i.val)) μ :=
    hasLaw_sum_centeredGaussian (hInd.precomp (show Function.Injective
      (Subtype.val : K j → ι) from Subtype.val_injective)) (fun i => hLaw i.val)
  refine ⟨AEMeasurable.of_eval fun j => (hLawBlock j).aemeasurable, ?_⟩
  rw [hI.map_fun_eq_pi_map (fun j => (hLawBlock j).aemeasurable)]
  congr 1
  funext j
  exact (hLawBlock j).map_eq

/-- A deterministic weighted Brownian sum split over any disjoint
classification of its cells has independent Gaussian block sums. -/
theorem hasLaw_brownianWeightedBlockSums {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : Monotone t) (g : Fin n → ℝ)
    (block : Fin n → J) :
    HasLaw (fun ω j => ∑ i : {i // block i = j},
      g i.val * (B (t i.val.succ) ω - B (t i.val.castSucc) ω))
      (Measure.pi fun j => gaussianReal 0 (∑ i : {i // block i = j},
        (NNReal.mk ((g i.val)^2) (sq_nonneg _)) * (t i.val.succ - t i.val.castSucc))) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hInd, hLaw⟩ := brownianWeightedIncrements_law hB ht g
  exact hasLaw_blockSums_centeredGaussian hInd hLaw block

end SineBetaMom

end
