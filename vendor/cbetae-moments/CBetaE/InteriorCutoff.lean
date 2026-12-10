/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BoundaryLayers
public import CBetaE.DensityContinuity
public import Mathlib.Topology.UrysohnsLemma

/-! # Continuous compactly supported truncations of the coefficient density -/

@[expose] public section

namespace CBetaE.Continuous

theorem exists_interior_cutoff (k q : ℕ) {eta : ℝ} (heta : 0 < eta) :
    ∃ f : C((FreeIndex k q → ℝ), ℝ),
      Set.EqOn f 1 (interiorCore k q eta) ∧ IsCompact (tsupport f) ∧
      tsupport f ⊆ strictRegion k q ∧ ∀ x, f x ∈ Set.Icc 0 1 :=
  exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_interiorCore k q eta)
    (isOpen_strictRegion k q) (interiorCore_subset_strictRegion k q heta)

theorem continuous_cutoff_density {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    (f : C((FreeIndex k q → ℝ), ℝ)) (hf : tsupport f ⊆ strictRegion k q) :
    Continuous (fun x => f x * (arrayDensity k q delta hd x).toReal) := by
  apply continuous_of_tsupport
  intro x hx
  have hxs : x ∈ strictRegion k q := hf (tsupport_mul_subset_left hx)
  have hdens : ContinuousAt (fun x => (arrayDensity k q delta hd x).toReal) x :=
    (isOpen_strictRegion k q).continuousOn_iff.mp
      (continuousOn_arrayDensity_toReal k q delta hd) hxs
  exact f.continuous.continuousAt.mul hdens

end CBetaE.Continuous

end
