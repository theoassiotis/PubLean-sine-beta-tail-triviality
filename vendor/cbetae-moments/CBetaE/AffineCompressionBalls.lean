/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffineCompression
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform interior balls for affine-gap regularisation -/

@[expose] public section

namespace CBetaE.Continuous

/-- A finite positive family has a common strictly positive lower bound, at most one half. -/
theorem finite_positive_lower_bound {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ i, c ≤ v i := by
  classical
  let p := ∏ i, min 1 (v i)
  have hp : 0 < p := Finset.prod_pos fun i _ => lt_min zero_lt_one (hv i)
  have hp1 : p ≤ 1 := Finset.prod_le_one₀
    (fun i _ => (lt_min zero_lt_one (hv i)).le) (fun i _ => min_le_left _ _)
  have hpi (i : ι) : p ≤ v i := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun j => min 1 (v j)) (s := {i}) (t := Finset.univ)
      (Finset.subset_univ _) (fun j _ => (lt_min zero_lt_one (hv j)).le)
      (fun j _ _ => min_le_left _ _)
    have hi : p ≤ min 1 (v i) := by simpa only [Finset.prod_singleton] using h
    exact hi.trans (min_le_right _ _)
  refine ⟨p / 2, by positivity, by linarith, fun i => ?_⟩
  linarith [hpi i]

/-- There are balls of radius proportional to eps around the contracted samples on
which every affine gap is positive and comparable to `gap(x)+eps`. All constants
are chosen before the boundary point, scale, and perturbed sample. -/
theorem affine_family_compression_balls {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ι → (E →ᵃ[ℝ] ℝ)) (c : E) (hc : ∀ i, 0 < f i c) :
    ∃ r : ℝ, 0 < r ∧ ∃ l : ℝ, 0 < l ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 → ∀ x : E, (∀ i, 0 ≤ f i x) →
        ∀ z : E, dist z (AffineMap.lineMap x c eps) ≤ r * eps → ∀ i,
          l * (f i x + eps) ≤ f i z ∧
          f i z ≤ (1 + f i c + l) * (f i x + eps) := by
  classical
  obtain ⟨c₀, hc₀, hc₀half, hc₀i⟩ := finite_positive_lower_bound (fun i => f i c) hc
  choose K hK using fun i => (f i).lipschitzWith_of_finiteDimensional
  let B : ℝ := (∑ i, (K i : ℝ)) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hKi (i : ι) : (K i : ℝ) ≤ B := by
    have h := Finset.single_le_sum (f := fun j => (K j : ℝ))
      (fun j _ => (K j).coe_nonneg) (Finset.mem_univ i)
    dsimp [B]
    linarith
  let r : ℝ := c₀ / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, c₀ / 2, by positivity, ?_⟩
  intro eps heps heps' x hx z hz i
  have heps0 : 0 ≤ eps := heps.le
  have hcomp := affine_eval_lineMap (f i) x c eps
  have hcl : c₀ * (f i x + eps) ≤ f i (AffineMap.lineMap x c eps) := by
    rw [hcomp]
    have h1 := mul_le_mul_of_nonneg_right
      (le_trans hc₀half (by linarith : (1 / 2 : ℝ) ≤ 1 - eps)) (hx i)
    have h2 := mul_le_mul_of_nonneg_right (hc₀i i) heps0
    nlinarith
  have hcu : f i (AffineMap.lineMap x c eps) ≤ (1 + f i c) * (f i x + eps) := by
    rw [hcomp]
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [hc i] : 1 - eps ≤ 1 + f i c) (hx i)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : f i c ≤ 1 + f i c) heps0
    nlinarith
  have hdist : dist (f i z) (f i (AffineMap.lineMap x c eps)) ≤ (c₀ / 2) * eps := by
    calc
      _ ≤ (K i : ℝ) * dist z (AffineMap.lineMap x c eps) := (hK i).dist_le_mul _ _
      _ ≤ (K i : ℝ) * (r * eps) := mul_le_mul_of_nonneg_left hz (K i).coe_nonneg
      _ ≤ B * (r * eps) := mul_le_mul_of_nonneg_right (hKi i) (mul_pos hr heps).le
      _ = (c₀ / 2) * eps := by dsimp [r]; field_simp
  rw [Real.dist_eq, abs_sub_le_iff] at hdist
  have hnonneg := mul_nonneg (div_pos hc₀ (by norm_num : (0 : ℝ) < 2)).le (hx i)
  constructor <;> nlinarith [hdist.1, hdist.2]

end CBetaE.Continuous

end
