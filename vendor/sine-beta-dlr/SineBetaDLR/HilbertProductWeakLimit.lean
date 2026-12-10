module

public import SineBetaDLR.HilbertWeakLimit
public import Mathlib.Order.Filter.IsBounded

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR
noncomputable section

variable {M : Type*} {H : M → Type*}
  [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)] [∀ m, CompleteSpace (H m)]

def hilbertProductWeakEmbedding (x : ∀ m, H m) : ∀ m, WeakDual ℝ (H m) :=
  fun m => hilbertWeakEmbedding (x m)

/-- One product cluster point retains simultaneous finite-coordinate information. -/
def HilbertProductWeakClusterPt {ι : Type*} (x : ∀ m, H m) (l : Filter ι) (u : ι → ∀ m, H m) : Prop :=
  MapClusterPt (hilbertProductWeakEmbedding x) l (fun n => hilbertProductWeakEmbedding (u n))

theorem HilbertProductWeakClusterPt.coordinate {ι : Type*} {x : ∀ m, H m} {l : Filter ι}
    {u : ι → ∀ m, H m} (hx : HilbertProductWeakClusterPt x l u) (m : M) :
    HilbertWeakClusterPt (x m) l (fun n => u n m) := by
  have hc : Continuous (fun f : ∀ j, WeakDual ℝ (H j) => f m) := continuous_apply m
  have hmap := hx.continuousAt_comp hc.continuousAt
  exact hmap

/-- Tychonoff applied to the coordinatewise Banach--Alaoglu balls. -/
theorem exists_hilbertProductWeakClusterPt {ι : Type*} (l : Filter ι) [NeBot l]
    (u : ι → ∀ m, H m) (B : M → ℝ) (hbound : ∀ᶠ n in l, ∀ m, ‖u n m‖ ≤ B m) :
    ∃ x : ∀ m, H m, (∀ m, ‖x m‖ ≤ B m) ∧ HilbertProductWeakClusterPt x l u := by
  let K : ∀ m, Set (WeakDual ℝ (H m)) := fun m =>
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (H m)) (B m)
  have hcompact : IsCompact (Set.pi univ K) :=
    isCompact_univ_pi (fun m => WeakDual.isCompact_closedBall (0 : StrongDual ℝ (H m)) (B m))
  have hmem : ∀ᶠ n in l, hilbertProductWeakEmbedding (u n) ∈ Set.pi univ K := by
    filter_upwards [hbound] with n hn
    intro m _
    simpa only [K, hilbertProductWeakEmbedding, hilbertWeakEmbedding,
      mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right,
      (InnerProductSpace.toDual ℝ (H m)).norm_map] using hn m
  obtain ⟨f, hf, hcluster⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  let x : ∀ m, H m := fun m => (InnerProductSpace.toDual ℝ (H m)).symm (f m).toStrongDual
  have hx : ∀ m, ‖x m‖ ≤ B m := by
    intro m
    have hm : ‖(f m).toStrongDual‖ ≤ B m := by
      simpa only [K, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hf m (mem_univ m)
    simpa only [x, (InnerProductSpace.toDual ℝ (H m)).symm.norm_map] using hm
  refine ⟨x, hx, ?_⟩
  have heq : hilbertProductWeakEmbedding x = f := by
    ext m
    simp only [hilbertProductWeakEmbedding, hilbertWeakEmbedding, x,
      LinearIsometryEquiv.apply_symm_apply, WeakDual.toWeakDual_toStrongDual]
  change MapClusterPt (hilbertProductWeakEmbedding x) l (fun n => hilbertProductWeakEmbedding (u n))
  rw [heq]
  exact hcluster

/-- Separate eventual bounds suffice for sequences, even if their thresholds
depend on the coordinate. Finite prefixes are absorbed before Tychonoff is used. -/
theorem exists_hilbertProductWeakClusterPt_of_sequence (u : ℕ → ∀ m, H m) (B : M → ℝ)
    (hbound : ∀ m, ∀ᶠ n : ℕ in atTop, ‖u n m‖ ≤ B m) :
    ∃ x : ∀ m, H m, (∀ m, ‖x m‖ ≤ B m) ∧ HilbertProductWeakClusterPt x atTop u := by
  have hglobal : ∀ m, ∃ C : ℝ, ∀ n, ‖u n m‖ ≤ C := by
    intro m
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖u n m‖) := ⟨B m, hbound m⟩
    obtain ⟨C, hC⟩ := hb.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  choose C hC using hglobal
  obtain ⟨x, -, hcluster⟩ := exists_hilbertProductWeakClusterPt atTop u C
    (Eventually.of_forall (fun n m => hC m n))
  refine ⟨x, ?_, hcluster⟩
  intro m
  have hB : 0 ≤ B m := by
    obtain ⟨n, hn⟩ := (hbound m).exists
    exact (norm_nonneg _).trans hn
  simpa using (hcluster.coordinate m).norm_image_le (ContinuousLinearMap.id ℝ (H m)) hB (hbound m)

theorem HilbertProductWeakClusterPt.functional_eq_of_tendsto {ι : Type*} {x : ∀ m, H m}
    {l : Filter ι} {u : ι → ∀ m, H m} (hx : HilbertProductWeakClusterPt x l u)
    (m : M) (ℓ : H m →L[ℝ] ℝ) {a : ℝ}
    (hℓ : Tendsto (fun n => ℓ (u n m)) l (𝓝 a)) : ℓ (x m) = a :=
  (hx.coordinate m).functional_eq_of_tendsto ℓ hℓ

/-- A scalar relation involving two coordinates is retained by the same
product cluster point; individual coordinate cluster points would not suffice. -/
theorem HilbertProductWeakClusterPt.pair_functional_eq_of_tendsto {ι : Type*}
    {x : ∀ m, H m} {l : Filter ι} {u : ι → ∀ m, H m}
    (hx : HilbertProductWeakClusterPt x l u) (m k : M)
    (ℓ : H m →L[ℝ] ℝ) (ψ : H k →L[ℝ] ℝ) {a : ℝ}
    (hlimit : Tendsto (fun n => ℓ (u n m) - ψ (u n k)) l (𝓝 a)) :
    ℓ (x m) - ψ (x k) = a := by
  let v := (InnerProductSpace.toDual ℝ (H m)).symm ℓ
  let w := (InnerProductSpace.toDual ℝ (H k)).symm ψ
  have hc : Continuous (fun f : ∀ j, WeakDual ℝ (H j) => f m v - f k w) :=
    ((WeakDual.eval_continuous v).comp (continuous_apply m)).sub
      ((WeakDual.eval_continuous w).comp (continuous_apply k))
  have hmap := hx.continuousAt_comp hc.continuousAt
  have hmap' : MapClusterPt (ℓ (x m) - ψ (x k)) l (fun n => ℓ (u n m) - ψ (u n k)) := by
    simpa only [Function.comp_def, hilbertProductWeakEmbedding, v, w,
      hilbertWeakEmbedding_apply_riesz] using hmap
  exact eq_of_nhds_neBot (hmap'.clusterPt.mono hlimit).neBot

/-- Every converging finite sum of coordinate tests passes to the common
product cluster point. Both the coordinates and the test functionals may vary. -/
theorem HilbertProductWeakClusterPt.finset_functionals_eq_of_tendsto {ι J : Type*}
    {x : ∀ m, H m} {l : Filter ι} {u : ι → ∀ m, H m}
    (hx : HilbertProductWeakClusterPt x l u) (s : Finset J)
    (coord : J → M) (ℓ : ∀ j, H (coord j) →L[ℝ] ℝ) {a : ℝ}
    (hlimit : Tendsto (fun n => ∑ j ∈ s, ℓ j (u n (coord j))) l (𝓝 a)) :
    (∑ j ∈ s, ℓ j (x (coord j))) = a := by
  let v := fun j => (InnerProductSpace.toDual ℝ (H (coord j))).symm (ℓ j)
  have hc : Continuous (fun f : ∀ m, WeakDual ℝ (H m) => ∑ j ∈ s, f (coord j) (v j)) :=
    continuous_finsetSum s (fun j _ => (WeakDual.eval_continuous (v j)).comp (continuous_apply (coord j)))
  have hmap := hx.continuousAt_comp hc.continuousAt
  have hmap' : MapClusterPt (∑ j ∈ s, ℓ j (x (coord j))) l
      (fun n => ∑ j ∈ s, ℓ j (u n (coord j))) := by
    simpa only [Function.comp_def, hilbertProductWeakEmbedding, v,
      hilbertWeakEmbedding_apply_riesz] using hmap
  exact eq_of_nhds_neBot (hmap'.clusterPt.mono hlimit).neBot

/-- Equal bounded-linear restrictions remain equal in the product weak limit. -/
theorem HilbertProductWeakClusterPt.restriction_eq_of_eventuallyEq
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ι : Type*} {x : ∀ m, H m} {l : Filter ι} {u : ι → ∀ m, H m}
    (hx : HilbertProductWeakClusterPt x l u) (m k : M)
    (A : H m →L[ℝ] G) (D : H k →L[ℝ] G)
    (hcompat : ∀ᶠ n in l, A (u n m) = D (u n k)) : A (x m) = D (x k) := by
  let y : G := A (x m) - D (x k)
  let ℓ : H m →L[ℝ] ℝ := (innerSL ℝ y).comp A
  let ψ : H k →L[ℝ] ℝ := (innerSL ℝ y).comp D
  have hzero : Tendsto (fun n => ℓ (u n m) - ψ (u n k)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hcompat] with n hn
    simp only [ℓ, ψ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hn, sub_self]
  have hscalar := hx.pair_functional_eq_of_tendsto m k ℓ ψ hzero
  have hnorm : ‖y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪y, A (x m) - D (x k)⟫_ℝ = 0
    rw [inner_sub_right]
    exact hscalar
  have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y])
  exact sub_eq_zero.mp hy

/-- Simultaneously solve an arbitrary family of coordinate linear tests. -/
theorem exists_hilbertProduct_limit_of_sequence {I : Type*}
    (u : ℕ → ∀ m, H m) (B : M → ℝ)
    (hbound : ∀ m, ∀ᶠ n : ℕ in atTop, ‖u n m‖ ≤ B m)
    (coord : I → M) (ℓ : ∀ i, H (coord i) →L[ℝ] ℝ) (a : I → ℝ)
    (hlimits : ∀ i, Tendsto (fun n => ℓ i (u n (coord i))) atTop (𝓝 (a i))) :
    ∃ x : ∀ m, H m, (∀ m, ‖x m‖ ≤ B m) ∧ (∀ i, ℓ i (x (coord i)) = a i) ∧
      HilbertProductWeakClusterPt x atTop u := by
  obtain ⟨x, hx, hcluster⟩ := exists_hilbertProductWeakClusterPt_of_sequence u B hbound
  exact ⟨x, hx, fun i => hcluster.functional_eq_of_tendsto (coord i) (ℓ i) (hlimits i), hcluster⟩

end
end SineBetaDLR

end
