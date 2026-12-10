/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CompactSamplingUniformity
public import CBetaE.CofinalPatternWeight
public import CBetaE.DensityContinuity

/-! # Uniform full-weight approximation away from all collisions -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE.Continuous

/-- The complete discrete weight converges uniformly over every compact subset
of the strict region. The compact set is fixed before the approximation scale. -/
theorem uniform_pattern_weight_on_compact {k q : ℕ} (hq : 0 < q)
    {delta : ℝ} (hd : 0 < delta) {K : Set (FreeIndex k q → ℝ)}
    (hK : IsCompact K) (hsub : K ⊆ strictRegion k q) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ N in atTop, ∀ a : IPattern N k q,
      restrict (normalisedSquare a.val) ∈ K →
        |a.val.weight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) -
          (arrayDensity k q delta hd (restrict (normalisedSquare a.val))).toReal| < eps := by
  let node : ∀ N : ℕ, IPattern N k q → (FreeIndex k q → ℝ) :=
    fun _ a => restrict (normalisedSquare a.val)
  let value : ∀ N : ℕ, IPattern N k q → ℝ :=
    fun N a => a.val.weight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1))
  have h := compact_sampling_uniformity (fun N => IPattern N k q) node value
    (realArrayDensity k q delta) hK (fun x hx => continuousAt_realArrayDensity hd (hsub hx))
    (by
      intro den hden a x hx ha
      have ht := tendsto_pattern_weight_interior_along den hden hq hd a (hsub hx) ha
      rw [arrayDensity_toReal_eq_realArrayDensity hd (hsub hx)] at ht
      exact ht)
  intro eps heps
  filter_upwards [h eps heps] with N hN
  intro a ha
  have ht := hN a ha
  have he := arrayDensity_toReal_eq_realArrayDensity hd (hsub ha)
  simpa only [node, value, he] using ht

end CBetaE.Continuous

end
