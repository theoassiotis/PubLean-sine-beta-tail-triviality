module

public import SineBetaMom.BrownianAdaptedIntegralCommonRefinement

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem brownianAdaptedPartitionSum_congr (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) {σ ρ : ℕ → ℝ} (n : ℕ)
    (h : ∀ i ≤ n, σ i = ρ i) :
    brownianAdaptedPartitionSum P F σ n = brownianAdaptedPartitionSum P F ρ n := by
  funext ω
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [h i hi'.le, h (i+1) (Nat.succ_le_of_lt hi')]

/-- Fine-grid comparison for arbitrary finite deterministic partitions.
The common-refinement construction is internal to the estimate. -/
theorem integral_brownianAdaptedPartitionSum_difference_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M)
    (σ ρ : ℕ → ℝ) (hσ : Monotone σ) (hρ : Monotone ρ) (n m : ℕ)
    (hstart : σ 0 = ρ 0) (hend : σ n = ρ m) {d η : ℝ}
    (hσmesh : ∀ i < n, σ (i+1)-σ i < d/2)
    (hρmesh : ∀ i < m, ρ (i+1)-ρ i < d/2)
    (hMod : ∀ s ∈ Icc (σ 0) (σ n), ∀ t ∈ Icc (σ 0) (σ n), dist s t < d →
      (∫ ω, ((F s ω).1-(F t ω).1)^2 + ((F s ω).2-(F t ω).2)^2 ∂P.law) ≤ η) :
    (∫ ω, (brownianAdaptedPartitionSum P F σ n ω -
      brownianAdaptedPartitionSum P F ρ m ω)^2 ∂P.law) ≤ η*(σ n-σ 0) := by
  obtain ⟨N,τ,r,s,hτ,hr,hs,hr0,hs0,hrn,hsm,hrσ,hsρ⟩ :=
    exists_brownianAdaptedCommonRefinement σ ρ hσ hρ n m hstart hend
  let A (j : ℕ) := τ (r (brownianAdaptedRefinementIndex r n j))
  let B (j : ℕ) := τ (s (brownianAdaptedRefinementIndex s m j))
  let C (j : ℕ) (ω : P.Sample) := (F (A j) ω).1-(F (B j) ω).1
  let D (j : ℕ) (ω : P.Sample) := (F (A j) ω).2-(F (B j) ω).2
  have hAm (j : ℕ) : @Measurable _ _ (noisePast P (τ j)) _ (F (A j)) :=
    (hF _).mono (monotone_noisePast P (hτ (brownianAdaptedRefinementIndex_left hr0 n j))) le_rfl
  have hBm (j : ℕ) : @Measurable _ _ (noisePast P (τ j)) _ (F (B j)) :=
    (hF _).mono (monotone_noisePast P (hτ (brownianAdaptedRefinementIndex_left hs0 m j))) le_rfl
  have hL (t : ℝ) : MemLp (F t) 2 P.law :=
    MemLp.of_bound ((hF t).mono (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall (hBound t))
  have hC (j : ℕ) := (hAm j).fst.sub (hBm j).fst
  have hD (j : ℕ) := (hAm j).snd.sub (hBm j).snd
  have hC₂ (j : ℕ) : MemLp (C j) 2 P.law := (hL _).fst.sub (hL _).fst
  have hD₂ (j : ℕ) : MemLp (D j) 2 P.law := (hL _).snd.sub (hL _).snd
  have hEq (ω : P.Sample) : brownianAdaptedPartitionSum P F σ n ω -
      brownianAdaptedPartitionSum P F ρ m ω =
      ∑ j ∈ Finset.range N, (C j ω*(noiseIncrement P (τ j) (τ (j+1)) ω).1 +
        D j ω*(noiseIncrement P (τ j) (τ (j+1)) ω).2) := by
    rw [brownianAdaptedPartitionSum_congr P F n (fun i hi ↦ (hrσ i hi).symm),
      brownianAdaptedPartitionSum_congr P F m (fun i hi ↦ (hsρ i hi).symm)]
    change brownianAdaptedPartitionSum P F (τ ∘ r) n ω -
      brownianAdaptedPartitionSum P F (τ ∘ s) m ω = _
    rw [brownianAdaptedPartitionSum_refinement P F τ hr hr0 n ω,
      brownianAdaptedPartitionSum_refinement P F τ hs hs0 m ω, hrn, hsm,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C,D,A,B]
    ring
  have hDiff (j : ℕ) (hj : j < N) : (∫ ω, C j ω^2+D j ω^2 ∂P.law) ≤ η := by
    let i := brownianAdaptedRefinementIndex r n j
    let k := brownianAdaptedRefinementIndex s m j
    have hi : i < n := brownianAdaptedRefinementIndex_lt hr0 (by simpa [hrn] using hj)
    have hk : k < m := brownianAdaptedRefinementIndex_lt hs0 (by simpa [hsm] using hj)
    have hAeq : A j = σ i := hrσ i hi.le
    have hBeq : B j = ρ k := hsρ k hk.le
    have hAr : τ j ≤ σ (i+1) := by
      rw [← hrσ (i+1) (Nat.succ_le_of_lt hi)]
      exact hτ (brownianAdaptedRefinementIndex_right hr0 (by simpa [hrn] using hj)).le
    have hBr : τ j ≤ ρ (k+1) := by
      rw [← hsρ (k+1) (Nat.succ_le_of_lt hk)]
      exact hτ (brownianAdaptedRefinementIndex_right hs0 (by simpa [hsm] using hj)).le
    have hAl : A j ≤ τ j := hτ (brownianAdaptedRefinementIndex_left hr0 n j)
    have hBl : B j ≤ τ j := hτ (brownianAdaptedRefinementIndex_left hs0 m j)
    have hAd : dist (A j) (τ j) < d/2 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAl)]
      rw [hAeq] at *
      exact (sub_le_sub_right hAr _).trans_lt (hσmesh i hi)
    have hBd : dist (B j) (τ j) < d/2 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hBl)]
      rw [hBeq] at *
      exact (sub_le_sub_right hBr _).trans_lt (hρmesh k hk)
    have hdist : dist (A j) (B j) < d := (dist_triangle_right _ _ _).trans_lt (by linarith)
    apply hMod (A j) ?_ (B j) ?_ hdist
    · rw [hAeq]
      exact ⟨hσ (Nat.zero_le _), hσ hi.le⟩
    · rw [hBeq]
      exact ⟨by rw [hstart]; exact hρ (Nat.zero_le _), by rw [hend]; exact hρ hk.le⟩
  simp_rw [hEq]
  rw [integral_adaptedNoiseSum_sq hNoise τ hτ N C D hC hD hC₂ hD₂]
  calc
    _ ≤ ∑ j ∈ Finset.range N, (τ (j+1)-τ j)*η := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hDiff j (Finset.mem_range.mp hj))
        (sub_nonneg.mpr (hτ (Nat.le_succ j)))
    _ = η*(σ n-σ 0) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
      have h0 : τ 0 = σ 0 := by simpa only [hr0] using hrσ 0 (Nat.zero_le _)
      have hN : τ N = σ n := by simpa only [hrn] using hrσ n le_rfl
      rw [h0,hN]
      ring

end SineBetaMom

end
