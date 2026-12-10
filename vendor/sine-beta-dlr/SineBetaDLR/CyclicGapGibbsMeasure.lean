module

public import SineBetaDLR.GapChamberVolume

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal NNReal BigOperators

namespace SineBetaDLR
noncomputable section

private theorem tilted_smul_finite_positive {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f : X → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (c • μ).tilted f = μ.tilted f := by
  let : NeZero (c • μ) := ⟨by
    intro h
    have hu := congrArg (fun ν : Measure X => ν univ) h
    change c * μ univ = 0 at hu
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hc0))⟩
  rw [← normalized_withDensity_exp_eq_tilted _ _ (hf.smul_measure hct),
    ← normalized_withDensity_exp_eq_tilted _ _ hf, lintegral_smul_measure,
    withDensity_smul_measure, smul_eq_mul, smul_smul]
  let z := ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ
  change ((c * z)⁻¹ * c) • _ = z⁻¹ • _
  have hc : (c * z)⁻¹ * c = z⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    calc
      c⁻¹ * z⁻¹ * c = z⁻¹ * c⁻¹ * c := by ac_rfl
      _ = _ := ENNReal.inv_mul_cancel_right hc0 hct
  rw [hc]

private theorem map_tilted_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} {f : Y → ℝ} (hg : Measurable g) (hf : Measurable f) :
    (μ.tilted (fun x => f (g x))).map g = (μ.map g).tilted f := by
  have hZ : (∫ y, Real.exp (f y) ∂μ.map g) = ∫ x, Real.exp (f (g x)) ∂μ :=
    integral_map_of_stronglyMeasurable hg hf.exp.stronglyMeasurable
  ext A hA
  rw [Measure.map_apply hg hA, tilted_apply' _ _ (hg hA), tilted_apply' _ _ hA, hZ,
    Measure.restrict_map hg hA]
  exact (lintegral_map (hf.exp.div_const _).ennreal_ofReal hg).symm

/-- Affine Lebesgue measure on the simplex of positive gaps, viewed as a
measure of gap vectors in the full ambient coordinates. -/
def positiveGapAffineVolume (n : ℕ) : Measure (Fin n → ℝ) :=
  ((volume : Measure (gapTangentSpace n)).restrict (affinePositiveGapSimplex n)).map (gapAffine n)

theorem ae_positiveGapAffineVolume_mem (n : ℕ) :
    ∀ᵐ x ∂positiveGapAffineVolume n, x ∈ positiveGapSimplex n := by
  unfold positiveGapAffineVolume
  exact (ae_map_iff (measurableEmbedding_gapAffine n).measurable.aemeasurable
    (measurableSet_positiveGapSimplex n)).mpr
    (ae_restrict_mem (isOpen_affinePositiveGapSimplex n).measurableSet)

/-- The geometric chart and cyclic invariance identify the rooted circular
law with the exact affine-volume tilt in (70). -/
theorem circularCyclicGapLaw_eq_affineGapGibbsLaw_map_of_chart_volume
    {β : ℝ} (hβ : 0 < β) (d : ℕ) {a : ℝ≥0∞}
    (hMap : ((volume : Measure (Fin d → ℝ)).restrict
      ((gapFromHead d) ⁻¹' positiveGapSimplex (d + 1))).map (gapFromHead d) =
        a • positiveGapAffineVolume (d + 1))
    (hRot : ∀ j : Fin (d + 1),
      (positiveGapAffineVolume (d + 1)).map (cyclicGapRotate j) = positiveGapAffineVolume (d + 1)) :
    circularCyclicGapLaw β (d + 1) = (affineGapGibbsLaw β (d + 1)).map (gapAffine (d + 1)) := by
  let n := d + 1
  let μ := (volume : Measure (gapTangentSpace n)).restrict (affinePositiveGapSimplex n)
  let ν := positiveGapAffineVolume n
  let f := fun x : Fin n → ℝ => -cyclicGapEnergy β x
  let : NeZero n := ⟨Nat.succ_ne_zero d⟩
  let : IsProbabilityMeasure (uniformRootedGapLaw n) := by
    unfold uniformRootedGapLaw
    infer_instance
  obtain ⟨c, hC⟩ := uniformRootedGapLaw_eq_smul_of_chart_volume d ν hMap
    (ae_positiveGapAffineVolume_mem n) hRot
  have hmass : ν univ = volume (affinePositiveGapSimplex n) := by
    change (μ.map (gapAffine n)) univ = _
    rw [Measure.map_apply (measurableEmbedding_gapAffine n).measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  have hν0 : ν univ ≠ 0 := hmass ▸ volume_affinePositiveGapSimplex_ne_zero n
  have hν : NeZero ν := ⟨fun h => hν0 (by simp [h])⟩
  have hc : c * ν univ = 1 := by
    calc
      c * ν univ = (c • ν) univ := rfl
      _ = uniformRootedGapLaw n univ := congrArg (fun μ => μ univ) hC.symm
      _ = 1 := measure_univ
  have hc0 : c ≠ 0 := by
    intro h
    simp [h] at hc
  have hct : c ≠ ⊤ := by
    intro h
    simp [h, ENNReal.top_mul, hν0] at hc
  have hf : Measurable f := (measurable_cyclicGapEnergy β n).neg
  have hG := (measurableEmbedding_gapAffine n).measurable
  have hInt : Integrable (fun x => Real.exp (f x)) ν := by
    change Integrable _ (μ.map (gapAffine n))
    exact (integrable_map_measure hf.exp.aestronglyMeasurable hG.aemeasurable).mpr
      (integrable_affineGapGibbsWeight hβ.le)
  change circularCyclicGapLaw β n = (affineGapGibbsLaw β n).map (gapAffine n)
  rw [circularCyclicGapLaw_eq_tilted_uniformRootedGapLaw hβ n, hC]
  change (c • ν).tilted f = (μ.tilted (fun z => f (gapAffine n z))).map (gapAffine n)
  rw [tilted_smul_finite_positive ν hInt hc0 hct, map_tilted_comp μ hG hf]
  rfl


/-- Equation (70): the law obtained by actually marking a circular particle
and listing its gaps is the Gibbs law on the intrinsic affine simplex. -/
theorem circularCyclicGapLaw_eq_affineGapGibbsLaw_map
    {β : ℝ} (hβ : 0 < β) (n : ℕ) [NeZero n] :
    circularCyclicGapLaw β n = (affineGapGibbsLaw β n).map (gapAffine n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    obtain ⟨a, _, ha⟩ := restrictedVolume_map_gapFromHead_eq_smul_affine d
    exact circularCyclicGapLaw_eq_affineGapGibbsLaw_map_of_chart_volume hβ d
      (a := (a : ℝ≥0∞)) ha restrictedVolume_affineSimplex_map_cyclicGapRotate

end
end SineBetaDLR
end
