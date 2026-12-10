/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BoundaryLayers
public import CBetaE.CompressedGridBalls
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Compressed balls around boundary samples stay in a thin boundary layer -/

@[expose] public section

namespace CBetaE.Continuous

theorem region_dist_le_one {k q : ℕ} {x y : FreeIndex k q → ℝ}
    (hx : x ∈ region k q) (hy : y ∈ region k q) : dist x y ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  have hxb := region_subset_cube k q hx
  have hyb := region_subset_cube k q hy
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [hxb.1 i, hxb.2 i, hyb.1 i, hyb.2 i]

theorem dist_compress_le {k q : ℕ} {x : FreeIndex k q → ℝ} (hx : x ∈ region k q)
    {eps : ℝ} (heps : 0 ≤ eps) : dist (compress k q eps x) x ≤ eps := by
  rw [compress, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg heps]
  have hc := strictRegion_subset_region k q (centre_mem_strictRegion k q)
  have h := region_dist_le_one hx hc
  exact (mul_le_mul_of_nonneg_left h heps).trans_eq (mul_one eps)

theorem uniform_gap_lipschitz_bound (k q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : GapIndex (k * q), ∀ x y : FreeIndex k q → ℝ,
      |gapAffine k q i x - gapAffine k q i y| ≤ B * dist x y := by
  classical
  choose K hK using fun i : GapIndex (k * q) => (gapAffine k q i).lipschitzWith_of_finiteDimensional
  let B : ℝ := (∑ i, (K i : ℝ)) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun i x y => ?_⟩
  have hi : (K i : ℝ) ≤ B := by
    have h := Finset.single_le_sum (f := fun j => (K j : ℝ))
      (fun j _ => (K j).coe_nonneg) (Finset.mem_univ i)
    dsimp [B]
    linarith
  exact (hK i).dist_le_mul x y |>.trans
    (mul_le_mul_of_nonneg_right hi dist_nonneg)

theorem compressed_ball_boundary_containment {k q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hgap : ∀ i : GapIndex (k * q), ∀ x y : FreeIndex k q → ℝ,
      |gapAffine k q i x - gapAffine k q i y| ≤ B * dist x y)
    {eps eta r : ℝ} (heps : 0 < eps) (hr : r ≤ 1)
    {x y : FreeIndex k q → ℝ} (hx : x ∈ boundaryLayer k q eta)
    (hy : y ∈ Metric.closedBall (compress k q eps x) (r * eps)) (hyreg : y ∈ region k q) :
    y ∈ boundaryLayer k q (eta + 2 * B * eps) := by
  have hdist : dist y x ≤ 2 * eps := by
    have ht := dist_triangle y (compress k q eps x) x
    have hc := dist_compress_le hx.1 heps.le
    have hb := Metric.mem_closedBall.mp hy
    have hr' := mul_le_mul_of_nonneg_right hr heps.le
    linarith
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
  change gapAffine k q i x ≤ eta at hi
  have hg := hgap i y x
  rw [abs_sub_le_iff] at hg
  have hb := mul_le_mul_of_nonneg_left hdist hB
  refine ⟨hyreg, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
  change gapAffine k q i y ≤ eta + 2 * B * eps
  nlinarith [hg.1]

end CBetaE.Continuous

end
