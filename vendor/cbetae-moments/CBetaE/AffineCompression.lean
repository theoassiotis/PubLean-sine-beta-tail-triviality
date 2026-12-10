/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

                                                               

                                                                           
                                                                          
                                                    
  

@[expose] public section

namespace CBetaE.Continuous

theorem affine_eval_lineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (x c : E) (eps : ℝ) :
    f (AffineMap.lineMap x c eps) = (1 - eps) * f x + eps * f c := by
  rw [AffineMap.lineMap_apply, f.map_vadd, map_smul, f.linear_apply_vsub]
  change eps * (f c - f x) + f x = _
  ring

/-- A quantitative comparison requiring no sign restriction on a later power. -/
theorem affine_gap_compression_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (x c : E) (hx : 0 ≤ f x) (_hc : 0 < f c)
    {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 2) :
    min (1 / 2) (f c) * (f x + eps) ≤ f (AffineMap.lineMap x c eps) ∧
      f (AffineMap.lineMap x c eps) ≤ max 1 (f c) * (f x + eps) := by
  rw [affine_eval_lineMap]
  have hl1 : min (1 / 2 : ℝ) (f c) ≤ 1 - eps :=
    (min_le_left _ _).trans (by linarith)
  have hl2 := min_le_right (1 / 2 : ℝ) (f c)
  have hu1 : 1 - eps ≤ max 1 (f c) :=
    (by linarith : 1 - eps ≤ 1).trans (le_max_left _ _)
  have hu2 := le_max_right (1 : ℝ) (f c)
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hl1 hx
    have h2 := mul_le_mul_of_nonneg_right hl2 heps
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hu1 hx
    have h2 := mul_le_mul_of_nonneg_right hu2 heps
    nlinarith

noncomputable def compress (k q : ℕ) (eps : ℝ) (x : FreeIndex k q → ℝ) :
    FreeIndex k q → ℝ := AffineMap.lineMap x (centre k q) eps

theorem gap_compress (k q : ℕ) (eps : ℝ) (x : FreeIndex k q → ℝ)
    (i : GapIndex (k * q)) :
    gapAffine k q i (compress k q eps x) =
      (1 - eps) * gapAffine k q i x + eps * gapAffine k q i (centre k q) :=
  affine_eval_lineMap _ _ _ _

theorem compress_mem_strictRegion {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ region k q) {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1) :
    compress k q eps x ∈ strictRegion k q := by
  apply (mem_strictRegion_iff_gaps _).mpr
  intro i
  rw [gap_compress]
  have h0 := (mem_region_iff_gaps x).mp hx i
  have hp := (mem_strictRegion_iff_gaps _).mp (centre_mem_strictRegion k q) i
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr heps') h0) (mul_pos heps hp)

theorem gap_compress_regularised_bounds {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ region k q) {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 2)
    (i : GapIndex (k * q)) :
    min (1 / 2) (gapAffine k q i (centre k q)) * (gapAffine k q i x + eps) ≤
      gapAffine k q i (compress k q eps x) ∧
    gapAffine k q i (compress k q eps x) ≤
      max 1 (gapAffine k q i (centre k q)) * (gapAffine k q i x + eps) :=
  affine_gap_compression_bounds _ _ _ ((mem_region_iff_gaps x).mp hx i)
    ((mem_strictRegion_iff_gaps _).mp (centre_mem_strictRegion k q) i) heps heps'

end CBetaE.Continuous

end
