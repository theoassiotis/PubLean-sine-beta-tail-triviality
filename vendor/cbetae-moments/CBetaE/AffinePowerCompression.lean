/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffineCompressionBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Signed affine-gap powers on compressed interior balls -/

@[expose] public section

namespace CBetaE.Continuous

theorem rpow_two_sided_comparison {u v c C p : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hC : 0 < C)
    (hl : c * v ≤ u) (hh : u ≤ C * v) :
    min (c ^ p) (C ^ p) * v ^ p ≤ u ^ p ∧
      u ^ p ≤ max (c ^ p) (C ^ p) * v ^ p := by
  have hvp : 0 ≤ v ^ p := (Real.rpow_pos_of_pos hv _).le
  by_cases hp : 0 ≤ p
  · have h1 := Real.rpow_le_rpow (mul_pos hc hv).le hl hp
    have h2 := Real.rpow_le_rpow hu.le hh hp
    rw [Real.mul_rpow hc.le hv.le] at h1
    rw [Real.mul_rpow hC.le hv.le] at h2
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hvp).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hvp)⟩
  · have hp' : p ≤ 0 := le_of_not_ge hp
    have h1 := Real.rpow_le_rpow_of_nonpos hu hh hp'
    have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hc hv) hl hp'
    rw [Real.mul_rpow hC.le hv.le] at h1
    rw [Real.mul_rpow hc.le hv.le] at h2
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hvp).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hvp)⟩

noncomputable def affinePowerProduct {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (f : ι → (E →ᵃ[ℝ] ℝ)) (p : ι → ℝ) (x : E) : ℝ :=
  ∏ i, (f i x) ^ (p i)

noncomputable def regularisedAffinePowerProduct {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (f : ι → (E →ᵃ[ℝ] ℝ)) (p : ι → ℝ)
    (eps : ℝ) (x : E) : ℝ := ∏ i, (f i x + eps) ^ (p i)

/-- A local two-sided density comparison valid for arbitrary signed exponents.
The constants are uniform in x, eps, and every point of the compressed ball. -/
theorem affine_power_compression_balls {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ι → (E →ᵃ[ℝ] ℝ)) (p : ι → ℝ) (c : E) (hc : ∀ i, 0 < f i c) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 → ∀ x : E, (∀ i, 0 ≤ f i x) →
        ∀ z : E, dist z (AffineMap.lineMap x c eps) ≤ r * eps →
          L * regularisedAffinePowerProduct f p eps x ≤ affinePowerProduct f p z ∧
          affinePowerProduct f p z ≤ U * regularisedAffinePowerProduct f p eps x ∧
          ∀ i, 0 < f i z := by
  obtain ⟨r, hr, l, hl, hball⟩ := affine_family_compression_balls f c hc
  let upper (i : ι) : ℝ := 1 + f i c + l
  have hu (i : ι) : 0 < upper i := by dsimp [upper]; linarith [hc i]
  let lowerPower (i : ι) : ℝ := min (l ^ p i) ((upper i) ^ p i)
  let upperPower (i : ι) : ℝ := max (l ^ p i) ((upper i) ^ p i)
  have hlp (i : ι) : 0 < lowerPower i :=
    lt_min (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos (hu i) _)
  have hup (i : ι) : 0 < upperPower i :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hl _) (le_max_left _ _)
  refine ⟨r, hr, ∏ i, lowerPower i, Finset.prod_pos (fun i _ => hlp i),
    ∏ i, upperPower i, Finset.prod_pos (fun i _ => hup i), ?_⟩
  intro eps heps heps' x hx z hz
  have hv (i : ι) : 0 < f i x + eps := add_pos_of_nonneg_of_pos (hx i) heps
  have hb (i : ι) := hball eps heps heps' x hx z hz i
  have hzpos (i : ι) : 0 < f i z := (mul_pos hl (hv i)).trans_le (hb i).1
  have hp (i : ι) := rpow_two_sided_comparison (p := p i)
    (hzpos i) (hv i) hl (hu i) (hb i).1 (hb i).2
  change (∏ i, lowerPower i) * (∏ i, (f i x + eps) ^ p i) ≤ ∏ i, (f i z) ^ p i ∧
    (∏ i, (f i z) ^ p i) ≤ (∏ i, upperPower i) * (∏ i, (f i x + eps) ^ p i) ∧
      ∀ i, 0 < f i z
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine ⟨?_, ?_, hzpos⟩
  · exact Finset.prod_le_prod₀
      (fun i _ => (mul_pos (hlp i) (Real.rpow_pos_of_pos (hv i) _)).le) (fun i _ => (hp i).1)
  · exact Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (hzpos i) _).le)
      (fun i _ => (hp i).2)

end CBetaE.Continuous

end
