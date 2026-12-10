module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A separating family of continuous probes determines the limit of
observations eventually confined to a compact set. -/

@[expose] public section

namespace CollisionNoncollision

open Filter Set
open scoped Topology

theorem exists_tendsto_of_compact_of_probe_limits {ι E : Type*} [TopologicalSpace E]
    {l : Filter ι} [NeBot l] {S : Set E} (hS : IsCompact S)
    {f : ι → E} (hf : ∀ᶠ i in l, f i ∈ S)
    (g : ℕ → E → ℝ) (hg : ∀ n, ContinuousOn (g n) S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ n, g n x ≠ g n y)
    (hlim : ∀ n, ∃ a : ℝ, Tendsto (g n ∘ f) l (𝓝 a)) :
    ∃ x ∈ S, Tendsto f l (𝓝 x) := by
  have hfMap : map f l ≤ 𝓟 S := tendsto_principal.mpr hf
  obtain ⟨x, hx, hxc⟩ := hS.exists_mapClusterPt hfMap
  refine ⟨x, hx, hS.tendsto_nhds_of_unique_mapClusterPt hf ?_⟩
  intro y hy hyc
  by_contra hne
  obtain ⟨n, hn⟩ := hsep y hy x hx hne
  obtain ⟨a, ha⟩ := hlim n
  have hcomp {z : E} (hz : z ∈ S) (hzc : MapClusterPt z l f) :
      MapClusterPt (g n z) l (g n ∘ f) := by
    apply hzc.tendsto_comp'
    exact (hg n z hz).mono_left (inf_le_inf_left _ hfMap)
  have heq {z : E} (hz : z ∈ S) (hzc : MapClusterPt z l f) : g n z = a := by
    by_contra hne
    exact (hcomp hz hzc).ne (((disjoint_nhds_nhds.mpr hne).mono_right ha).eq_bot)
  exact hn ((heq hy hyc).trans (heq hx hxc).symm)

end CollisionNoncollision

end
