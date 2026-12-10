module

public import SineBetaMom.BrownianAdaptedIntegralSubdivision

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedWeightedFineSum (P : PhaseModel) (F : ℝ → P.Sample → ℝ × ℝ)
    (H : ℝ → P.Sample → ℝ) (σ : ℕ → ℝ) (k r : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range k, H (σ i) ω * brownianAdaptedUniformSum P F (σ i) (σ (i+1)) r ω

def brownianAdaptedWeightedIntegralRow {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M)
    (H : ℝ → P.Sample → ℝ) (σ : ℕ → ℝ) (hσ : Monotone σ) (k : ℕ)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ 0) (σ k)))
    (ω : P.Sample) : ℝ :=
  ∑ i : Fin k, H (σ i.val) ω * brownianAdaptedUniformIntegral hNoise hF hBound
    (hσ (Nat.le_succ i.val))
    (hCont.mono fun ω hω ↦ hω.mono (Icc_subset_Icc (hσ (Nat.zero_le _))
      (hσ (Nat.succ_le_of_lt i.isLt)))) ω

theorem tendsto_brownianAdaptedWeightedFineSum_row {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K)
    (σ : ℕ → ℝ) (hσ : Monotone σ) (k : ℕ)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ 0) (σ k))) :
    MemLp (brownianAdaptedWeightedIntegralRow hNoise hF hBound H σ hσ k hCont) 2 P.law ∧
      (∀ r, MemLp (brownianAdaptedWeightedFineSum P F H σ k r) 2 P.law) ∧
      Tendsto (fun r ↦ eLpNorm (brownianAdaptedWeightedFineSum P F H σ k r -
        brownianAdaptedWeightedIntegralRow hNoise hF hBound H σ hσ k hCont) 2 P.law)
        atTop (𝓝 0) := by
  let hc (i : Fin k) : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ i.val) (σ (i.val+1))) :=
    hCont.mono fun ω hω ↦ hω.mono
      (Icc_subset_Icc (hσ (Nat.zero_le i.val)) (hσ (Nat.succ_le_of_lt i.isLt)))
  let I (i : Fin k) := brownianAdaptedUniformIntegral hNoise hF hBound (hσ (Nat.le_succ i.val)) (hc i)
  let X (i : Fin k) (r : ℕ) := H (σ i.val) * brownianAdaptedUniformSum P F (σ i.val) (σ (i.val+1)) r
  let Y (i : Fin k) := H (σ i.val) * I i
  have hI (i : Fin k) := (brownianAdaptedUniformIntegral_spec hNoise hF hBound
    (hσ (Nat.le_succ i.val)) (hc i)).2.1
  have hm (i : Fin k) : Measurable (H (σ i.val)) :=
    (hH _).mono (noisePast_le_space hNoise _) le_rfl
  have hX (i : Fin k) (r : ℕ) : MemLp (X i r) 2 P.law :=
    brownianAdaptedIntegral_bounded_mul_memLp (hm i) (hHB _) (brownianAdaptedUniformSum_memLp
      hNoise hF hBound (hσ (Nat.le_succ i.val)) r)
  have hY (i : Fin k) : MemLp (Y i) 2 P.law :=
    brownianAdaptedIntegral_bounded_mul_memLp (hm i) (hHB _) (hI i)
  have hT (i : Fin k) : Tendsto (fun r ↦ eLpNorm (X i r-Y i) 2 P.law) atTop (𝓝 0) :=
    tendsto_eLpNorm_brownianAdaptedIntegral_bounded_mul (hm i) (hHB _)
      (brownianAdaptedUniformSum_memLp hNoise hF hBound (hσ (Nat.le_succ i.val))) (hI i)
      (brownianAdaptedUniformIntegral_spec hNoise hF hBound (hσ (Nat.le_succ i.val)) (hc i)).2.2
  have hXeq (r : ℕ) : (fun ω ↦ ∑ i : Fin k, X i r ω) = brownianAdaptedWeightedFineSum P F H σ k r := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun i ↦ H (σ i) ω *
      brownianAdaptedUniformSum P F (σ i) (σ (i+1)) r ω) k
  have hYeq : (fun ω ↦ ∑ i : Fin k, Y i ω) =
      brownianAdaptedWeightedIntegralRow hNoise hF hBound H σ hσ k hCont := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hYeq]
    exact memLp_finsetSum _ (fun i _ ↦ hY i)
  · intro r
    rw [← hXeq r]
    exact memLp_finsetSum _ (fun i _ ↦ hX i r)
  · simpa only [hXeq, hYeq] using
      tendsto_eLpNorm_brownianAdaptedIntegral_finset_sum X Y hX hY hT Finset.univ

private theorem adapted_weighted_blocks (k r : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k*r), f j) =
      ∑ i ∈ Finset.range k, ∑ l ∈ Finset.range r, f (i*r+l) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem brownianAdaptedWeightedFineSum_eq_refined (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) (H : ℝ → P.Sample → ℝ) (σ : ℕ → ℝ)
    (k : ℕ) {r : ℕ} (hr : 0 < r) (ω : P.Sample) :
    brownianAdaptedWeightedFineSum P F H σ k r ω =
      ∑ j ∈ Finset.range (k*r), H (σ (j/r)) ω *
        ((F (brownianAdaptedSubdivision σ r j) ω).1 *
          (noiseIncrement P (brownianAdaptedSubdivision σ r j)
            (brownianAdaptedSubdivision σ r (j+1)) ω).1 +
        (F (brownianAdaptedSubdivision σ r j) ω).2 *
          (noiseIncrement P (brownianAdaptedSubdivision σ r j)
            (brownianAdaptedSubdivision σ r (j+1)) ω).2) := by
  rw [adapted_weighted_blocks]
  unfold brownianAdaptedWeightedFineSum
  apply Finset.sum_congr rfl
  intro i _
  unfold brownianAdaptedUniformSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.mp hl
  have hdiv : (i*r+l)/r=i := by
    rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hl', add_zero]
  rw [hdiv, brownianAdaptedSubdivision_cell σ hr i l hl'.le,
    show i*r+l+1=i*r+(l+1) by omega,
    brownianAdaptedSubdivision_cell σ hr i (l+1) (Nat.succ_le_of_lt hl')]

end SineBetaMom

end
