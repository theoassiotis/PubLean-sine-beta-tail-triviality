module

public import CollisionNoncollision.Configuration
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The midpoint/difference change of variables in the proof of Lemma 3.2. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal Matrix

noncomputable section

/-- Send `(x,y)` to `((x+y)/2,(x-y)/2)`. -/
@[no_expose] def diagonalCenter (q : Tuple 2) : Tuple 2 :=
  ![(q 0 + q 1) / 2, (q 0 - q 1) / 2]

/-- The inverse takes midpoint `m` and signed half-difference `t` to `(m+t,m-t)`. -/
@[no_expose] def diagonalUncenter (q : Tuple 2) : Tuple 2 :=
  ![q 0 + q 1, q 0 - q 1]

@[simp] theorem diagonalUncenter_center (q : Tuple 2) :
    diagonalUncenter (diagonalCenter q) = q := by
  funext i
  fin_cases i <;> simp [diagonalCenter, diagonalUncenter] <;> ring

@[simp] theorem diagonalCenter_uncenter (q : Tuple 2) :
    diagonalCenter (diagonalUncenter q) = q := by
  funext i
  fin_cases i <;> simp [diagonalCenter, diagonalUncenter]

theorem continuous_diagonalUncenter : Continuous diagonalUncenter :=
  continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 0).add (continuous_apply 1)
    · exact (continuous_apply 0).sub (continuous_apply 1)

theorem continuous_diagonalCenter : Continuous diagonalCenter :=
  continuous_pi fun i => by
    fin_cases i
    · exact ((continuous_apply 0).add (continuous_apply 1)).div_const 2
    · exact ((continuous_apply 0).sub (continuous_apply 1)).div_const 2

/-- The absolute Jacobian of the inverse midpoint map is two. -/
theorem map_diagonalCenter_volume :
    Measure.map diagonalCenter (volume : Measure (Tuple 2)) = (2 : ℝ≥0∞) • volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]
  have hd : A.det = -(1 / 2 : ℝ) := by norm_num [A, Matrix.det_fin_two_of]
  have he : (Matrix.toLin' A : Tuple 2 → Tuple 2) = diagonalCenter := by
    funext q i
    fin_cases i <;> simp [A, Matrix.toLin'_apply', Matrix.mulVecLin, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, diagonalCenter] <;> ring
  rw [← he, Real.map_matrix_volume_pi_eq_smul_volume_pi (hd.trans_ne (by norm_num)), hd]
  norm_num

/-- Change of variables on any measurable region in midpoint coordinates. -/
theorem lintegral_diagonalCoordinates {A : Set (Tuple 2)} (hA : MeasurableSet A)
    {f : Tuple 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in diagonalCenter ⁻¹' A, f q) = 2 * ∫⁻ p in A, f (diagonalUncenter p) := by
  let g := A.indicator (f ∘ diagonalUncenter)
  have hg : Measurable g := (hf.comp continuous_diagonalUncenter.measurable).indicator hA
  have he : (fun q => g (diagonalCenter q)) = (diagonalCenter ⁻¹' A).indicator f := by
    funext q
    by_cases hq : diagonalCenter q ∈ A <;> simp [g, hq]
  have hm := lintegral_map hg continuous_diagonalCenter.measurable
    (μ := (volume : Measure (Tuple 2)))
  rw [map_diagonalCenter_volume, lintegral_smul_measure, he,
    lintegral_indicator (continuous_diagonalCenter.measurable hA)] at hm
  simpa [g, lintegral_indicator hA] using hm.symm

/-- The pair weight acquires exactly `2^β` in the midpoint coordinates. -/
theorem diagonalUncenter_weight (β : ℝ) (p : Tuple 2) :
    |diagonalUncenter p 0 - diagonalUncenter p 1| ^ β = 2 ^ β * |p 1| ^ β := by
  have he : diagonalUncenter p 0 - diagonalUncenter p 1 = 2 * p 1 := by
    simp [diagonalUncenter]
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]

/-- A uniform midpoint strip lies in the original open square when its
midpoints and half-width stay a positive distance from the endpoints. -/
theorem diagonalUncenter_mem_square {a b l u R m t : ℝ}
    (hl : l < a - R) (hu : b + R < u) (hm : m ∈ Icc a b) (ht : t ∈ Icc (-R) R) :
    diagonalUncenter ![m, t] ∈ univ.pi (fun _ => Ioo l u) := by
  intro i _
  fin_cases i
  · exact ⟨by simpa [diagonalUncenter] using (show l < m + t by linarith [hm.1, ht.1]),
      by simpa [diagonalUncenter] using (show m + t < u by linarith [hm.2, ht.2])⟩
  · exact ⟨by simpa [diagonalUncenter] using (show l < m - t by linarith [hm.1, ht.2]),
      by simpa [diagonalUncenter] using (show m - t < u by linarith [hm.2, ht.1])⟩

set_option backward.isDefEq.respectTransparency false in
/-- The half-difference derivative is the difference of the two particle
partial derivatives. This is the smooth identity applied to the approximants. -/
theorem hasDerivAt_diagonalSlice {v : Tuple 2 → ℝ} {m t : ℝ}
    (hv : DifferentiableAt ℝ v (diagonalUncenter ![m, t])) :
    HasDerivAt (fun s => v (diagonalUncenter ![m, s]))
      (fderiv ℝ v (diagonalUncenter ![m, t]) (Pi.single 0 1) -
        fderiv ℝ v (diagonalUncenter ![m, t]) (Pi.single 1 1)) t := by
  have h : HasDerivAt (fun s => diagonalUncenter ![m, s]) (![1, -1] : Tuple 2) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [diagonalUncenter] using HasDerivAt.const_add m (hasDerivAt_id' t)
    · simpa [diagonalUncenter] using HasDerivAt.const_sub m (hasDerivAt_id' t)
  have he : (![1, -1] : Tuple 2) = Pi.single 0 1 - Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  have hcomp := hv.hasFDerivAt.comp_hasDerivAt t h
  rw [he, map_sub] at hcomp
  exact hcomp

end

end CollisionNoncollision

end
