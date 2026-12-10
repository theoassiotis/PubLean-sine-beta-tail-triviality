/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffinePowerCompression
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! # A local integral bound for regularised affine-power samples -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

/-- A sampled regularised density, times its lattice cell scale, is bounded by a
fixed multiple of the continuous density mass in a compressed interior ball.
The extended nonnegative integral remains meaningful without any finiteness
assumption. The radius can be used with the disjoint-grid-ball theorem. -/
theorem affine_power_local_integral {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ((ι → ℝ) →ᵃ[ℝ] ℝ)) (p : κ → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 < f i c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 → ∀ x : ι → ℝ, (∀ i, 0 ≤ f i x) →
        ENNReal.ofReal (C * regularisedAffinePowerProduct f p eps x * eps ^ Fintype.card ι) ≤
          (∫⁻ z in Metric.closedBall (AffineMap.lineMap x c eps) (r * eps),
            ENNReal.ofReal (affinePowerProduct f p z)) ∧
        ∀ z ∈ Metric.closedBall (AffineMap.lineMap x c eps) (r * eps), ∀ i, 0 < f i z := by
  obtain ⟨r₀, hr₀, L, hL, _U, _hU, hb⟩ := affine_power_compression_balls f p c hc
  let r := min r₀ (1 / 8)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hrr : r ≤ r₀ := min_le_left _ _
  let C := L * (2 * r) ^ Fintype.card ι
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r, hr, min_le_right _ _, C, hC, ?_⟩
  intro eps heps heps' x hx
  have hreg : 0 < regularisedAffinePowerProduct f p eps x :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hx i) heps) _
  have hle (z : ι → ℝ) (hz : z ∈ Metric.closedBall (AffineMap.lineMap x c eps) (r * eps)) :
      ENNReal.ofReal (L * regularisedAffinePowerProduct f p eps x) ≤
        ENNReal.ofReal (affinePowerProduct f p z) := by
    apply ENNReal.ofReal_le_ofReal
    exact (hb eps heps heps' x hx z
      ((Metric.mem_closedBall.mp hz).trans (mul_le_mul_of_nonneg_right hrr heps.le))).1
  constructor
  · calc
      ENNReal.ofReal (C * regularisedAffinePowerProduct f p eps x * eps ^ Fintype.card ι) =
          ENNReal.ofReal (L * regularisedAffinePowerProduct f p eps x) *
            volume (Metric.closedBall (AffineMap.lineMap x c eps) (r * eps)) := by
        rw [Real.volume_pi_closedBall _ (mul_pos hr heps).le,
          ← ENNReal.ofReal_mul (mul_pos hL hreg).le]
        apply congrArg ENNReal.ofReal
        dsimp [C]
        rw [show 2 * (r * eps) = (2 * r) * eps by ring, mul_pow]
        ring
      _ = ∫⁻ _z in Metric.closedBall (AffineMap.lineMap x c eps) (r * eps),
          ENNReal.ofReal (L * regularisedAffinePowerProduct f p eps x) :=
        (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_closedBall hle
  · intro z hz
    exact (hb eps heps heps' x hx z
      ((Metric.mem_closedBall.mp hz).trans (mul_le_mul_of_nonneg_right hrr heps.le))).2.2

end CBetaE.Continuous

end
