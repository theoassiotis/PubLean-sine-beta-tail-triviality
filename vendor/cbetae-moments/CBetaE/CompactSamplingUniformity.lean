/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! # Uniform convergence on compact sets from cofinal sampling limits -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

/-- A compactness principle for finite or varying sampling carriers. A limit
valid along every cofinal sequence and every convergent choice of sample points
is uniform over the samples in a fixed compact set. -/
theorem compact_sampling_uniformity {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    (T : ℕ → Type*) (node : ∀ N, T N → E) (value : ∀ N, T N → ℝ)
    (f : E → ℝ) {K : Set E} (hK : IsCompact K) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hseq : ∀ den : ℕ → ℕ, Tendsto den atTop atTop → ∀ a : ∀ j, T (den j),
      ∀ x ∈ K, Tendsto (fun j => node (den j) (a j)) atTop (𝓝 x) →
        Tendsto (fun j => value (den j) (a j)) atTop (𝓝 (f x))) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ N in atTop, ∀ a : T N,
      node N a ∈ K → |value N a - f (node N a)| < eps := by
  classical
  intro eps heps
  by_contra h
  have hbad : ∀ n : ℕ, ∃ N : ℕ, ∃ a : T N,
      n ≤ N ∧ node N a ∈ K ∧ eps ≤ |value N a - f (node N a)| := by
    intro n
    by_contra hn
    apply h
    apply eventually_atTop.mpr
    refine ⟨n, fun N hN a ha => ?_⟩
    by_contra he
    exact hn ⟨N, a, hN, ha, le_of_not_gt he⟩
  choose den a hden hnode herr using hbad
  have hdeninf : Tendsto den atTop atTop := tendsto_atTop_mono hden tendsto_id
  obtain ⟨x, hx, s, hs, hsub⟩ := hK.isSeqCompact hnode
  have hv := hseq (den ∘ s) (hdeninf.comp hs.tendsto_atTop) (fun j => a (s j)) x hx hsub
  have hfval := Filter.Tendsto.comp (hf x hx) hsub
  have habs := (hv.sub hfval).abs
  simp only [sub_self, abs_zero] at habs
  have hev := habs.eventually (eventually_lt_nhds heps)
  obtain ⟨j, hj⟩ := hev.exists
  exact (not_lt_of_ge (herr (s j))) hj

end CBetaE

end
