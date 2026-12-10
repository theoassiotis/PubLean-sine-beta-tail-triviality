module

public import SineBetaDLR.CyclicGapAffinePotential
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators NNReal ENNReal

namespace SineBetaDLR
noncomputable section

/-- Filling in the final coordinate by the sum constraint gives the
ordinary chart used in the marked Jacobian. -/
def gapFromHead (d : ℕ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u ((d + 1 : ℕ) - ∑ i, u i)

/-- Dropping the last coordinate of the sum-zero space is a linear equivalence. -/
def gapHeadLinearEquiv (d : ℕ) : gapTangentSpace (d+1) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x.val.ofLp i.castSucc
  invFun u := ⟨WithLp.toLp 2 (Fin.snoc u (-∑ i, u i)), by
    change gapEuclideanSum (d+1) (WithLp.toLp 2 (Fin.snoc u (-∑ i, u i))) = 0
    rw [gapEuclideanSum_apply, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
  left_inv x := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      have h := gapTangentSpace_sum_zero x
      rw [Fin.sum_univ_castSucc] at h
      linarith
    · simp only [Fin.snoc_castSucc]
  right_inv u := by
    ext i
    change (@Fin.snoc d (fun _ => ℝ) u (-∑ i, u i)) i.castSucc = u i
    simp only [Fin.snoc_castSucc]
  map_add' x y := rfl
  map_smul' c x := rfl

@[simp] theorem gapHeadLinearEquiv_apply (d : ℕ) (x : gapTangentSpace (d+1)) (i : Fin d) :
    gapHeadLinearEquiv d x i = x.val.ofLp i.castSucc := rfl

@[simp] theorem gapHeadLinearEquiv_symm_apply (d : ℕ) (u : Fin d → ℝ) (i : Fin (d+1)) :
    ((gapHeadLinearEquiv d).symm u).val.ofLp i = (@Fin.snoc d (fun _ => ℝ) u (-∑ j, u j)) i := rfl

def gapHeadToTangent (d : ℕ) (u : Fin d → ℝ) : gapTangentSpace (d+1) :=
  (gapHeadLinearEquiv d).symm (u - 1)

theorem measurable_gapHeadToTangent (d : ℕ) : Measurable (gapHeadToTangent d) :=
  (gapHeadLinearEquiv d).symm.toContinuousLinearEquiv.continuous.measurable.comp
    (measurable_id.sub_const _)

theorem gapAffine_comp_gapHeadToTangent (d : ℕ) :
    gapAffine (d+1) ∘ gapHeadToTangent d = gapFromHead d := by
  funext u i
  rw [Function.comp_apply, gapAffine_apply, gapHeadToTangent, gapHeadLinearEquiv_symm_apply]
  unfold gapFromHead
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, Finset.sum_sub_distrib, Pi.sub_apply, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  · simp [Fin.snoc_castSucc]

theorem measurable_gapFromHead (d : ℕ) : Measurable (gapFromHead d) := by
  rw [← gapAffine_comp_gapHeadToTangent]
  exact (measurableEmbedding_gapAffine _).measurable.comp (measurable_gapHeadToTangent d)

theorem volume_map_gapHeadToTangent_eq_smul (d : ℕ) :
    ∃ c : ℝ≥0, 0 < c ∧
      (volume : Measure (Fin d → ℝ)).map (gapHeadToTangent d) =
        c • (volume : Measure (gapTangentSpace (d+1))) := by
  let e := (gapHeadLinearEquiv d).symm.toContinuousLinearEquiv
  let ν : Measure (gapTangentSpace (d+1)) := (volume : Measure (Fin d → ℝ)).map e
  have hMap : (volume : Measure (Fin d → ℝ)).map (gapHeadToTangent d) = ν := by
    change (volume : Measure (Fin d → ℝ)).map (e ∘ (fun u => u - 1)) = _
    have hm : Measurable (fun u : Fin d → ℝ => u - 1) := measurable_id.sub_const _
    rw [← Measure.map_map e.continuous.measurable hm, map_sub_right_eq_self]
  rw [hMap]
  let _ := e.isAddHaarMeasure_map (volume : Measure (Fin d → ℝ))
  refine ⟨addHaarScalarFactor ν volume, addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume, ?_⟩
  exact isAddLeftInvariant_eq_smul ν volume

/-- Coordinate Lebesgue measure on the positive simplex differs from its
intrinsic Euclidean volume by one strictly positive finite scalar. -/
theorem restrictedVolume_map_gapFromHead_eq_smul_affine (d : ℕ) :
    ∃ c : ℝ≥0, 0 < c ∧
      ((volume : Measure (Fin d → ℝ)).restrict (gapFromHead d ⁻¹' positiveGapSimplex (d+1))).map
          (gapFromHead d) =
        c • ((volume : Measure (gapTangentSpace (d+1))).restrict (affinePositiveGapSimplex (d+1))).map
          (gapAffine (d+1)) := by
  obtain ⟨c, hc, hVol⟩ := volume_map_gapHeadToTangent_eq_smul d
  refine ⟨c, hc, ?_⟩
  let U := affinePositiveGapSimplex (d+1)
  have hU : MeasurableSet U := (isOpen_affinePositiveGapSimplex _).measurableSet
  rw [← gapAffine_comp_gapHeadToTangent, preimage_comp, ← Measure.map_map
    (measurableEmbedding_gapAffine _).measurable (measurable_gapHeadToTangent d)]
  change (((volume : Measure (Fin d → ℝ)).restrict (gapHeadToTangent d ⁻¹' U)).map
    (gapHeadToTangent d)).map (gapAffine (d+1)) = _
  rw [← restrict_map (measurable_gapHeadToTangent d) hU, hVol, Measure.restrict_smul,
    Measure.map_smul c (measurableEmbedding_gapAffine _).measurable.aemeasurable]


/-- An index permutation acts orthogonally on the sum-zero tangent space. -/
def gapTangentPermutation {n : ℕ} (e : Fin n ≃ Fin n) :
    gapTangentSpace n ≃ₗᵢ[ℝ] gapTangentSpace n := by
  let p := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have hApply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      (p x).ofLp i = x.ofLp (e i) := by
    change x.ofLp (e.symm.symm i) = _
    rw [Equiv.symm_symm]
  have hInv (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      (p.symm x).ofLp i = x.ofLp (e.symm i) := by
    dsimp [p]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  have hp (x : gapTangentSpace n) : p x.val ∈ gapTangentSpace n := by
    change gapEuclideanSum n (p x.val) = 0
    simp_rw [gapEuclideanSum_apply, hApply]
    rw [Equiv.sum_comp e, gapTangentSpace_sum_zero]
  have hps (x : gapTangentSpace n) : p.symm x.val ∈ gapTangentSpace n := by
    change gapEuclideanSum n (p.symm x.val) = 0
    simp_rw [gapEuclideanSum_apply, hInv]
    rw [Equiv.sum_comp e.symm, gapTangentSpace_sum_zero]
  exact {
    toFun x := ⟨p x.val, hp x⟩
    invFun x := ⟨p.symm x.val, hps x⟩
    left_inv x := Subtype.ext (p.symm_apply_apply x.val)
    right_inv x := Subtype.ext (p.apply_symm_apply x.val)
    map_add' x y := Subtype.ext (map_add p x.val y.val)
    map_smul' c x := Subtype.ext (map_smul p c x.val)
    norm_map' x := p.norm_map x.val }

@[simp] theorem gapAffine_gapTangentPermutation {n : ℕ} (e : Fin n ≃ Fin n)
    (x : gapTangentSpace n) (i : Fin n) :
    gapAffine n (gapTangentPermutation e x) i = gapAffine n x (e i) := by
  change x.val.ofLp (e.symm.symm i) + 1 = x.val.ofLp (e i) + 1
  rw [Equiv.symm_symm]

/-- Affine simplex volume is invariant under all cyclic rotations. -/
theorem restrictedVolume_affineSimplex_map_cyclicGapRotate {n : ℕ} [NeZero n] (j : Fin n) :
    (((volume : Measure (gapTangentSpace n)).restrict (affinePositiveGapSimplex n)).map
      (gapAffine n)).map (cyclicGapRotate j) =
      ((volume : Measure (gapTangentSpace n)).restrict (affinePositiveGapSimplex n)).map
        (gapAffine n) := by
  let e := Equiv.addRight j
  let p := gapTangentPermutation e
  let U := affinePositiveGapSimplex n
  have hp : Measurable p := p.continuous.measurable
  have hU : MeasurableSet U := (isOpen_affinePositiveGapSimplex n).measurableSet
  have hpres : p ⁻¹' U = U := by
    ext x
    change ((∀ i, 0 < gapAffine n (p x) i) ∧ ∑ i, gapAffine n (p x) i = (n : ℝ)) ↔
      ((∀ i, 0 < gapAffine n x i) ∧ ∑ i, gapAffine n x i = (n : ℝ))
    rw [gapAffine_sum, gapAffine_sum]
    simp only [and_true, p, gapAffine_gapTangentPermutation]
    constructor
    · intro h i
      simpa only [e.apply_symm_apply] using h (e.symm i)
    · exact fun h i => h (e i)
  have hComp : cyclicGapRotate j ∘ gapAffine n = gapAffine n ∘ p := by
    ext x i
    change gapAffine n x (i+j) = gapAffine n (p x) i
    exact (gapAffine_gapTangentPermutation e x i).symm
  rw [Measure.map_map (measurable_cyclicGapRotate j) (measurableEmbedding_gapAffine n).measurable,
    hComp, ← Measure.map_map (measurableEmbedding_gapAffine n).measurable hp]
  have hRes : ((volume : Measure (gapTangentSpace n)).restrict U).map p = volume.restrict U := by
    calc
      _ = (volume.restrict (p ⁻¹' U)).map p := by rw [hpres]
      _ = ((volume : Measure (gapTangentSpace n)).map p).restrict U := (restrict_map hp hU).symm
      _ = _ := by rw [p.measurePreserving.map_eq]
  rw [hRes]

end
end SineBetaDLR
end
