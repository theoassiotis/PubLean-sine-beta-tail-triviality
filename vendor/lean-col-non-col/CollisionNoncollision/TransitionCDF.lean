module

public import CollisionNoncollision.SemigroupIndicators
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Transition probabilities for the form semigroup via a standard Borel
coordinate and rational cumulative distribution functions. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

def coordinateHalfLine (q : ℚ) : Set Configuration :=
  embeddingReal Configuration ⁻¹' Iic (q : ℝ)

theorem measurableSet_coordinateHalfLine (q : ℚ) : MeasurableSet (coordinateHalfLine q) :=
  measurable_embeddingReal Configuration measurableSet_Iic

theorem coordinateHalfLine_mono : Monotone coordinateHalfLine :=
  fun _ _ h => preimage_mono (Iic_subset_Iic.mpr (by exact_mod_cast h))

theorem iUnion_coordinateHalfLine_nat : (⋃ n : ℕ, coordinateHalfLine n) = univ := by
  ext θ
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge (embeddingReal Configuration θ)
  exact ⟨n, by simpa [coordinateHalfLine] using hn⟩

theorem iInter_coordinateHalfLine_neg_nat : (⋂ n : ℕ, coordinateHalfLine (-(n : ℚ))) = ∅ := by
  ext θ
  simp only [mem_iInter, mem_empty_iff_false, iff_false]
  intro hθ
  obtain ⟨n, hn⟩ := exists_nat_gt (- embeddingReal Configuration θ)
  have hnθ : embeddingReal Configuration θ ≤ -(n : ℝ) := by
    simpa [coordinateHalfLine] using hθ n
  linarith

theorem iInter_coordinateHalfLine_of_tendsto {q : ℚ} {r : ℕ → ℚ} (hranti : StrictAnti r)
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ))) :
    (⋂ n, coordinateHalfLine (r n)) = coordinateHalfLine q := by
  ext θ
  simp only [mem_iInter, coordinateHalfLine, mem_preimage, mem_Iic]
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hrlim
  · intro hθ n
    have hh := le_of_tendsto hrlim ((eventually_ge_atTop n).mono fun j hj =>
      (show (r j : ℝ) ≤ (r n : ℝ) by exact_mod_cast hranti.antitone hj))
    exact hθ.trans hh

/-- The original (L^2) representatives on the countable real half-line family. -/
def formTransitionCDF (μ : Law) (t : ℝ≥0) (θ : Configuration) (q : ℚ) : ℝ :=
  formSemigroup μ t (configurationIndicator μ (measurableSet_coordinateHalfLine q)) θ

theorem measurable_formTransitionCDF (μ : Law) (t : ℝ≥0) :
    Measurable (formTransitionCDF μ t) := by
  apply measurable_pi_iff.mpr
  intro q
  exact (Lp.stronglyMeasurable (formSemigroup μ t
    (configurationIndicator μ (measurableSet_coordinateHalfLine q)))).measurable

private theorem ae_tendsto_formTransitionCDF_nat {μ : Law} (hcl : Closable μ) (t : ℝ≥0) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n : ℕ => formTransitionCDF μ t θ n) atTop (𝓝 1) := by
  let A (n : ℕ) := coordinateHalfLine n
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine n
  have hmono : Monotone A := coordinateHalfLine_mono.comp Nat.mono_cast
  have hUnion : (⋃ n, A n) = univ := iUnion_coordinateHalfLine_nat
  have he := (configurationIndicator_congr μ hUnion (.iUnion hA) .univ).trans (configurationIndicator_univ μ)
  have ht := ae_tendsto_formSemigroup_configurationIndicator_iUnion hcl t hA hmono
  rw [he, formSemigroup_constant] at ht
  filter_upwards [ht, (memLp_const (μ := (μ : Measure Configuration)) (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp]
    with θ hθ hOne
  change constantL2 μ 1 θ = 1 at hOne
  rwa [hOne] at hθ

private theorem ae_tendsto_formTransitionCDF_neg_nat {μ : Law} (hcl : Closable μ) (t : ℝ≥0) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n : ℕ => formTransitionCDF μ t θ (- (n : ℚ))) atTop (𝓝 0) := by
  let A (n : ℕ) := coordinateHalfLine (- (n : ℚ))
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine _
  have hanti : Antitone A := fun _ _ h => coordinateHalfLine_mono (neg_le_neg (by exact_mod_cast h))
  have hInter : (⋂ n, A n) = ∅ := iInter_coordinateHalfLine_neg_nat
  have he := (configurationIndicator_congr μ hInter (.iInter hA) .empty).trans (configurationIndicator_empty μ)
  have ht := ae_tendsto_formSemigroup_configurationIndicator_iInter hcl t hA hanti
  rw [he, map_zero] at ht
  filter_upwards [ht, Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (μ : Measure Configuration)] with θ hθ hzero
  have hz : (0 : ConfigurationL2 μ) θ = 0 := hzero
  rwa [hz] at hθ

private theorem ae_tendsto_formTransitionCDF_right {μ : Law} (hcl : Closable μ) (t : ℝ≥0) (q : ℚ)
    {r : ℕ → ℚ} (hranti : StrictAnti r) (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ))) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n : ℕ => formTransitionCDF μ t θ (r n)) atTop (𝓝 (formTransitionCDF μ t θ q)) := by
  let A (n : ℕ) := coordinateHalfLine (r n)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine _
  have hanti : Antitone A := coordinateHalfLine_mono.comp_antitone hranti.antitone
  have hInter : (⋂ n, A n) = coordinateHalfLine q := iInter_coordinateHalfLine_of_tendsto hranti hrlim
  have he := configurationIndicator_congr μ hInter (.iInter hA) (measurableSet_coordinateHalfLine q)
  have ht := ae_tendsto_formSemigroup_configurationIndicator_iInter hcl t hA hanti
  rwa [he] at ht

theorem ae_isRatStieltjesPoint_formTransitionCDF {μ : Law} (hcl : Closable μ) (t : ℝ≥0) :
    ∀ᵐ θ ∂(μ : Measure Configuration), IsRatStieltjesPoint (formTransitionCDF μ t) θ := by
  have hMono : ∀ᵐ θ ∂(μ : Measure Configuration), Monotone (formTransitionCDF μ t θ) :=
    ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun r =>
      (ae_all_iff (ι := (q ≤ r))).mpr fun hqr =>
        ae_formSemigroup_configurationIndicator_le hcl t (measurableSet_coordinateHalfLine q)
          (measurableSet_coordinateHalfLine r) (coordinateHalfLine_mono hqr)))
  have hB := ae_all_iff.mpr (fun q : ℚ =>
    ae_formSemigroup_configurationIndicator_mem_Icc hcl t (measurableSet_coordinateHalfLine q))
  choose r hranti hrgt hrlim using fun q : ℚ => Real.exists_seq_rat_strictAnti_tendsto (q : ℝ)
  have hRight := ae_all_iff.mpr (fun q => ae_tendsto_formTransitionCDF_right hcl t q (hranti q) (hrlim q))
  filter_upwards [hMono, hB, ae_tendsto_formTransitionCDF_nat hcl t,
    ae_tendsto_formTransitionCDF_neg_nat hcl t, hRight] with θ hm hb hTop hBot hRight
  let F := formTransitionCDF μ t θ
  have hBound q : F q ∈ Icc (0 : ℝ) 1 := hb q
  have hAbove : BddAbove (range F) := ⟨1, by rintro _ ⟨q, rfl⟩; exact (hBound q).2⟩
  have hBelow : BddBelow (range F) := ⟨0, by rintro _ ⟨q, rfl⟩; exact (hBound q).1⟩
  have htsup : (⨆ q : ℚ, F q) = 1 := le_antisymm
    (ciSup_le fun q => (hBound q).2) (le_of_tendsto' hTop fun n => le_ciSup hAbove (n : ℚ))
  have htinf : (⨅ q : ℚ, F q) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hBot fun n => ciInf_le hBelow (- (n : ℚ)))
    (le_ciInf fun q => (hBound q).1)
  refine ⟨hm, htsup ▸ tendsto_atTop_ciSup hm hAbove, htinf ▸ tendsto_atBot_ciInf hm hBelow, ?_⟩
  intro q
  have hSubBelow : BddBelow (range (fun p : Ioi q => F p)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact (hBound p).1⟩
  let p (n : ℕ) : Ioi q := ⟨r q n, by exact_mod_cast hrgt q n⟩
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (hRight q)
    (fun n => ciInf_le hSubBelow (p n))) ?_
  exact le_ciInf fun p => hm (le_of_lt p.property)

def realTransitionKernelOfCDF (F : Configuration → ℚ → ℝ) (hF : Measurable F) : Kernel Configuration ℝ where
  toFun θ := (stieltjesOfMeasurableRat F hF θ).measure
  measurable' := measurable_measure_stieltjesOfMeasurableRat hF

instance (F : Configuration → ℚ → ℝ) (hF : Measurable F) : IsMarkovKernel (realTransitionKernelOfCDF F hF) where
  isProbabilityMeasure θ := instIsProbabilityMeasure_stieltjesOfMeasurableRat hF θ

theorem realTransitionKernelOfCDF_Iic {F : Configuration → ℚ → ℝ} (hF : Measurable F)
    {θ : Configuration} (hθ : IsRatStieltjesPoint F θ) (q : ℚ) :
    (realTransitionKernelOfCDF F hF θ) (Iic (q : ℝ)) = ENNReal.ofReal (F θ q) := by
  change (stieltjesOfMeasurableRat F hF θ).measure (Iic (q : ℝ)) = _
  rw [measure_stieltjesOfMeasurableRat_Iic, stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint hθ]

/-- A genuine Markov kernel on the real coordinate, giving the prescribed
form-semigroup values on each rational half-line almost everywhere. -/
def formTransitionRealKernel (μ : Law) (t : ℝ≥0) : Kernel Configuration ℝ :=
  realTransitionKernelOfCDF (formTransitionCDF μ t) (measurable_formTransitionCDF μ t)

instance (μ : Law) (t : ℝ≥0) : IsMarkovKernel (formTransitionRealKernel μ t) := by
  unfold formTransitionRealKernel
  infer_instance

theorem ae_formTransitionRealKernel_Iic {μ : Law} (hcl : Closable μ) (t : ℝ≥0) (q : ℚ) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((formTransitionRealKernel μ t θ) (Iic (q : ℝ))).toReal = formTransitionCDF μ t θ q := by
  filter_upwards [ae_isRatStieltjesPoint_formTransitionCDF hcl t,
    ae_formSemigroup_configurationIndicator_mem_Icc hcl t (measurableSet_coordinateHalfLine q)] with θ hθ h01
  rw [formTransitionRealKernel, realTransitionKernelOfCDF_Iic _ hθ q]
  exact ENNReal.toReal_ofReal h01.1

end

end CollisionNoncollision

end
