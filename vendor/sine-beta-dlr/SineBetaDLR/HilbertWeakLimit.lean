module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz embedding with the weak-star topology on its codomain. -/
def hilbertWeakEmbedding (x : H) : WeakDual ℝ H :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)

/-- Weak clustering uses a filter, so no sequential compactness or separability
assumption is built into the statement. -/
def HilbertWeakClusterPt {ι : Type*} (x : H) (l : Filter ι) (u : ι → H) : Prop :=
  MapClusterPt (hilbertWeakEmbedding x) l (fun n => hilbertWeakEmbedding (u n))

/-- A norm-bounded family in a real Hilbert space has a weak cluster point in
the same closed ball. This is Banach--Alaoglu transported by the Riesz isometry. -/
theorem exists_hilbertWeakClusterPt {ι : Type*} (l : Filter ι) [NeBot l] (u : ι → H)
    {M : ℝ} (hbound : ∀ᶠ n in l, ‖u n‖ ≤ M) :
    ∃ x : H, ‖x‖ ≤ M ∧ HilbertWeakClusterPt x l u := by
  have hcompact := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) M
  have hmem : ∀ᶠ n in l, hilbertWeakEmbedding (u n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M := by
    filter_upwards [hbound] with n hn
    simpa only [mem_preimage, hilbertWeakEmbedding, StrongDual.toStrongDual_toWeakDual,
      Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ H).norm_map] using hn
  obtain ⟨f, hf, hcluster⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  let x : H := (InnerProductSpace.toDual ℝ H).symm f.toStrongDual
  have hx : ‖x‖ ≤ M := by
    have hf' : ‖f.toStrongDual‖ ≤ M := by simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hf
    simpa only [x, (InnerProductSpace.toDual ℝ H).symm.norm_map] using hf'
  refine ⟨x, hx, ?_⟩
  have heq : hilbertWeakEmbedding x = f := by
    simp only [hilbertWeakEmbedding, x, LinearIsometryEquiv.apply_symm_apply,
      WeakDual.toWeakDual_toStrongDual]
  change MapClusterPt (hilbertWeakEmbedding x) l (fun n => hilbertWeakEmbedding (u n))
  rw [heq]
  exact hcluster

theorem hilbertWeakEmbedding_apply_riesz (x : H) (ℓ : H →L[ℝ] ℝ) :
    hilbertWeakEmbedding x ((InnerProductSpace.toDual ℝ H).symm ℓ) = ℓ x := by
  change ⟪x, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ = ℓ x
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Every continuous linear functional preserves weak clustering. -/
theorem HilbertWeakClusterPt.map_functional {ι : Type*} {x : H} {l : Filter ι} {u : ι → H}
    (hx : HilbertWeakClusterPt x l u) (ℓ : H →L[ℝ] ℝ) :
    MapClusterPt (ℓ x) l (fun n => ℓ (u n)) := by
  have h := hx.continuousAt_comp (WeakDual.eval_continuous ((InnerProductSpace.toDual ℝ H).symm ℓ)).continuousAt
  simpa only [Function.comp_def, hilbertWeakEmbedding_apply_riesz] using h

/-- A converging scalar constraint passes to every weak cluster point. -/
theorem HilbertWeakClusterPt.functional_eq_of_tendsto {ι : Type*} {x : H} {l : Filter ι} {u : ι → H}
    (hx : HilbertWeakClusterPt x l u) (ℓ : H →L[ℝ] ℝ) {a : ℝ}
    (hℓ : Tendsto (fun n => ℓ (u n)) l (𝓝 a)) : ℓ x = a :=
  eq_of_nhds_neBot ((hx.map_functional ℓ).clusterPt.mono hℓ).neBot

/-- All prescribed continuous-linear constraints are satisfied simultaneously;
the index family can have arbitrary cardinality. -/
theorem exists_hilbert_limit_of_functional_limits {ι I : Type*} (l : Filter ι) [NeBot l]
    (u : ι → H) {M : ℝ} (hbound : ∀ᶠ n in l, ‖u n‖ ≤ M)
    (ℓ : I → H →L[ℝ] ℝ) (a : I → ℝ)
    (hlimits : ∀ i, Tendsto (fun n => ℓ i (u n)) l (𝓝 (a i))) :
    ∃ x : H, ‖x‖ ≤ M ∧ (∀ i, ℓ i x = a i) ∧ HilbertWeakClusterPt x l u := by
  obtain ⟨x, hx, hcluster⟩ := exists_hilbertWeakClusterPt l u hbound
  exact ⟨x, hx, fun i => hcluster.functional_eq_of_tendsto (ℓ i) (hlimits i), hcluster⟩

/-- Sequence specialization of the simultaneous-constraint compactness theorem. -/
theorem exists_hilbert_limit_of_sequence {I : Type*} (u : ℕ → H) {M : ℝ}
    (hbound : ∀ n, ‖u n‖ ≤ M) (ℓ : I → H →L[ℝ] ℝ) (a : I → ℝ)
    (hlimits : ∀ i, Tendsto (fun n => ℓ i (u n)) atTop (𝓝 (a i))) :
    ∃ x : H, ‖x‖ ≤ M ∧ ∀ i, ℓ i x = a i := by
  obtain ⟨x, hx, hconstraints, -⟩ := exists_hilbert_limit_of_functional_limits atTop u
    (Eventually.of_forall hbound) ℓ a hlimits
  exact ⟨x, hx, hconstraints⟩

/-- The weak closedness of a norm ball after a bounded linear map. The target
need not be separable or complete. -/
theorem HilbertWeakClusterPt.norm_image_le
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ι : Type*} {x : H} {l : Filter ι} {u : ι → H}
    (hx : HilbertWeakClusterPt x l u) (A : H →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in l, ‖A (u n)‖ ≤ C) : ‖A x‖ ≤ C := by
  let ℓ : H →L[ℝ] ℝ := (innerSL ℝ (A x)).comp A
  have hscalar : ∀ᶠ n in l, ℓ (u n) ≤ ‖A x‖ * C := by
    filter_upwards [hbound] with n hn
    exact (real_inner_le_norm (A x) (A (u n))).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hclosed : ℓ x ∈ closure (Iic (‖A x‖ * C)) :=
    (hx.map_functional ℓ).clusterPt.mem_closure_of_mem (Iic (‖A x‖ * C)) hscalar
  have hle : ℓ x ≤ ‖A x‖ * C := by
    simpa only [isClosed_Iic.closure_eq, mem_Iic] using hclosed
  change ⟪A x, A x⟫_ℝ ≤ ‖A x‖ * C at hle
  rw [real_inner_self_eq_norm_sq] at hle
  nlinarith [norm_nonneg (A x)]

/-- Simultaneous linear constraints and any family of eventual bounds on
bounded linear Hilbert-valued images pass to a single weak cluster point. -/
theorem exists_hilbert_limit_with_image_bounds
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ι I J : Type*} (l : Filter ι) [NeBot l] (u : ι → H) {M : ℝ}
    (hbound : ∀ᶠ n in l, ‖u n‖ ≤ M)
    (ℓ : I → H →L[ℝ] ℝ) (a : I → ℝ)
    (hlimits : ∀ i, Tendsto (fun n => ℓ i (u n)) l (𝓝 (a i)))
    (A : J → H →L[ℝ] G) (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (himages : ∀ j, ∀ᶠ n in l, ‖A j (u n)‖ ≤ C j) :
    ∃ x : H, ‖x‖ ≤ M ∧ (∀ i, ℓ i x = a i) ∧ (∀ j, ‖A j x‖ ≤ C j) ∧
      HilbertWeakClusterPt x l u := by
  obtain ⟨x, hx, hconstraints, hcluster⟩ :=
    exists_hilbert_limit_of_functional_limits l u hbound ℓ a hlimits
  exact ⟨x, hx, hconstraints, fun j => hcluster.norm_image_le (A j) (hC j) (himages j), hcluster⟩

end
end SineBetaDLR

end
