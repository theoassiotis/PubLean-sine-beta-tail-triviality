module

public import SineBetaMom.BrownianAdaptedIntegralWeightedRow

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedMultiplyCoefficient {Ω : Type*} (H : ℝ → Ω → ℝ)
    (F : ℝ → Ω → ℝ × ℝ) (t : ℝ) (ω : Ω) : ℝ × ℝ := H t ω • F t ω

theorem brownianAdaptedMultiplyCoefficient_bound {Ω : Type*}
    {H : ℝ → Ω → ℝ} {F : ℝ → Ω → ℝ × ℝ} {K M : ℝ}
    (hH : ∀ t ω, |H t ω| ≤ K) (hF : ∀ t ω, ‖F t ω‖ ≤ M) (t : ℝ) (ω : Ω) :
    ‖brownianAdaptedMultiplyCoefficient H F t ω‖ ≤ |K| * |M| := by
  rw [brownianAdaptedMultiplyCoefficient, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((hH t ω).trans (le_abs_self _)) ((hF t ω).trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)

/-- Quantitative freezing error on every subdivision of a coarse
partition. Its bound is uniform in the subdivision rank. -/
theorem integral_brownianAdaptedWeightedFineSum_error_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K)
    (σ : ℕ → ℝ) (hσ : Monotone σ) (k : ℕ) {r : ℕ} (hr : 0 < r) {d η : ℝ}
    (hmesh : ∀ i < k, σ (i+1)-σ i < d)
    (hMod : ∀ s ∈ Icc (σ 0) (σ k), ∀ t ∈ Icc (σ 0) (σ k), dist s t < d →
      (∫ ω, (H s ω-H t ω)^2 ∂P.law) ≤ η) :
    (∫ ω, (brownianAdaptedWeightedFineSum P F H σ k r ω -
      brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F)
        (brownianAdaptedSubdivision σ r) (k*r) ω)^2 ∂P.law) ≤
      2*M^2*η*(σ k-σ 0) := by
  let τ := brownianAdaptedSubdivision σ r
  let V (j : ℕ) (ω : P.Sample) := H (σ (j/r)) ω-H (τ j) ω
  let C (j : ℕ) (ω : P.Sample) := V j ω*(F (τ j) ω).1
  let D (j : ℕ) (ω : P.Sample) := V j ω*(F (τ j) ω).2
  have hτ := monotone_brownianAdaptedSubdivision hσ r
  have hVm (j : ℕ) : @Measurable _ _ (noisePast P (τ j)) _ (V j) :=
    ((hH _).mono (monotone_noisePast P (brownianAdaptedSubdivision_mem_cell hσ hr j).1) le_rfl).sub (hH _)
  have hVb (j : ℕ) (ω : P.Sample) : |V j ω| ≤ 2*K :=
    (abs_sub _ _).trans (by simpa only [two_mul] using add_le_add (hHB _ ω) (hHB _ ω))
  have hL (t : ℝ) : MemLp (F t) 2 P.law :=
    MemLp.of_bound ((hF t).mono (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall (hFB t))
  have hV₂ (j : ℕ) : MemLp (V j) 2 P.law :=
    MemLp.of_bound ((hVm j).mono (noisePast_le_space hNoise _) le_rfl).aestronglyMeasurable (2*K)
      (Eventually.of_forall (hVb j))
  have hC₂ (j : ℕ) : MemLp (C j) 2 P.law := brownianAdaptedIntegral_bounded_mul_memLp
    ((hVm j).mono (noisePast_le_space hNoise _) le_rfl) (hVb j) (hL _).fst
  have hD₂ (j : ℕ) : MemLp (D j) 2 P.law := brownianAdaptedIntegral_bounded_mul_memLp
    ((hVm j).mono (noisePast_le_space hNoise _) le_rfl) (hVb j) (hL _).snd
  have hCm (j : ℕ) := (hVm j).mul (hF (τ j)).fst
  have hDm (j : ℕ) := (hVm j).mul (hF (τ j)).snd
  have hEq (ω : P.Sample) : brownianAdaptedWeightedFineSum P F H σ k r ω -
      brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F) τ (k*r) ω =
      ∑ j ∈ Finset.range (k*r),
        (C j ω*(noiseIncrement P (τ j) (τ (j+1)) ω).1 +
          D j ω*(noiseIncrement P (τ j) (τ (j+1)) ω).2) := by
    rw [brownianAdaptedWeightedFineSum_eq_refined P F H σ k hr ω]
    unfold brownianAdaptedPartitionSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C,D,V,τ,brownianAdaptedMultiplyCoefficient]
    ring
  have hI (j : ℕ) (hj : j < k*r) : (∫ ω, C j ω^2+D j ω^2 ∂P.law) ≤ 2*M^2*η := by
    have hq : j/r < k := (Nat.div_lt_iff_lt_mul hr).mpr hj
    have hcell := brownianAdaptedSubdivision_mem_cell hσ hr j
    have hdist : dist (σ (j/r)) (τ j) < d := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcell.1)]
      exact (sub_le_sub_right hcell.2 _).trans_lt (hmesh _ hq)
    have hModj := hMod _ ⟨hσ (Nat.zero_le _), hσ hq.le⟩ _
      ⟨(hσ (Nat.zero_le _)).trans hcell.1, hcell.2.trans (hσ (Nat.succ_le_of_lt hq))⟩ hdist
    calc
      _ ≤ ∫ ω, 2*M^2*(V j ω)^2 ∂P.law := by
        apply integral_mono ((hC₂ j).integrable_sq.add (hD₂ j).integrable_sq)
          ((hV₂ j).integrable_sq.const_mul _)
        intro ω
        change C j ω^2+D j ω^2 ≤ 2*M^2*(V j ω)^2
        have h₁ := sq_le_sq.mpr (((norm_fst_le (F (τ j) ω)).trans (hFB _ ω)).trans (le_abs_self M))
        have h₂ := sq_le_sq.mpr (((norm_snd_le (F (τ j) ω)).trans (hFB _ ω)).trans (le_abs_self M))
        calc
          _ = (V j ω)^2*((F (τ j) ω).1^2+(F (τ j) ω).2^2) := by change (V j ω * (F (τ j) ω).1)^2 + (V j ω * (F (τ j) ω).2)^2 = _; ring
          _ ≤ (V j ω)^2*(2*M^2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ = _ := by ring
      _ = 2*M^2*(∫ ω, (V j ω)^2 ∂P.law) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hModj (by positivity)
  change (∫ ω, (brownianAdaptedWeightedFineSum P F H σ k r ω -
    brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F) τ (k*r) ω)^2 ∂P.law) ≤ _
  simp_rw [hEq]
  rw [integral_adaptedNoiseSum_sq hNoise τ hτ (k*r) C D hCm hDm hC₂ hD₂]
  calc
    _ ≤ ∑ j ∈ Finset.range (k*r), (τ (j+1)-τ j)*(2*M^2*η) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hI j (Finset.mem_range.mp hj))
        (sub_nonneg.mpr (hτ (Nat.le_succ j)))
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
      have h0 : τ 0 = σ 0 := by simpa only [Nat.zero_mul] using brownianAdaptedSubdivision_mul σ hr 0
      have hkr : τ (k*r) = σ k := brownianAdaptedSubdivision_mul σ hr k
      rw [h0,hkr]
      ring

end SineBetaMom

end
