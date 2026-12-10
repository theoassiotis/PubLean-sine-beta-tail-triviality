module

public import SineBetaMom.BrownianAdaptedIntegral

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem adapted_sum_range_blocks (n r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n*r), f i) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range r, f (j*r+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem adapted_real_sum_refinement (B g : ℝ → ℝ) (a b : ℝ)
    (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ i ∈ Finset.range n, g (phaseEulerUniformGrid a b n i) *
      (B (phaseEulerUniformGrid a b n (i+1)) - B (phaseEulerUniformGrid a b n i))) =
      ∑ i ∈ Finset.range (n*r), g (phaseEulerUniformGrid a b n (i/r)) *
        (B (phaseEulerUniformGrid a b (n*r) (i+1)) - B (phaseEulerUniformGrid a b (n*r) i)) := by
  let X (i : ℕ) := B (phaseEulerUniformGrid a b (n*r) i)
  let u := phaseEulerUniformGrid a b n
  rw [adapted_sum_range_blocks]
  apply Finset.sum_congr rfl
  intro j _
  have hJ (k : ℕ) (hk : k < r) : (j*r+k)/r = j := by
    rw [Nat.mul_comm j r, Nat.mul_add_div hr, Nat.div_eq_of_lt hk, add_zero]
  have hWeight :
      (∑ k ∈ Finset.range r, g (u ((j*r+k)/r)) * (X (j*r+k+1)-X (j*r+k))) =
      ∑ k ∈ Finset.range r, g (u j) * (X (j*r+k+1)-X (j*r+k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hJ k (Finset.mem_range.mp hk)]
  change _ = ∑ k ∈ Finset.range r, g (u ((j*r+k)/r)) * (X (j*r+k+1)-X (j*r+k))
  rw [hWeight, ← Finset.mul_sum]
  have hT (m : ℕ) :
      (∑ k ∈ Finset.range m, (X (j*r+k+1)-X (j*r+k))) = X (j*r+m)-X (j*r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show j*r + m.succ = j*r+m+1 by omega]
      ring
  rw [hT]
  have hL : X (j*r) = B (u j) := by simp only [X, u, phaseEulerUniformGrid_refine a b hr]
  have hR : X (j*r+r) = B (u (j+1)) := by
    rw [← Nat.succ_mul]
    simp only [X, u, phaseEulerUniformGrid_refine a b hr]
  rw [hL, hR]

theorem brownianAdaptedUniformSum_refinement (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) (a b : ℝ) (n : ℕ) {r : ℕ} (hr : 0 < r) (ω : P.Sample) :
    brownianAdaptedUniformSum P F a b n ω =
      ∑ i ∈ Finset.range (n*r),
        ((F (phaseEulerUniformGrid a b n (i/r)) ω).1 *
          (noiseIncrement P (phaseEulerUniformGrid a b (n*r) i)
            (phaseEulerUniformGrid a b (n*r) (i+1)) ω).1 +
        (F (phaseEulerUniformGrid a b n (i/r)) ω).2 *
          (noiseIncrement P (phaseEulerUniformGrid a b (n*r) i)
            (phaseEulerUniformGrid a b (n*r) (i+1)) ω).2) := by
  simp only [brownianAdaptedUniformSum, noiseIncrement, Prod.fst_sub, Prod.snd_sub,
    Finset.sum_add_distrib]
  rw [adapted_real_sum_refinement (fun t ↦ (P.noise t ω).1) (fun t ↦ (F t ω).1) a b n hr,
    adapted_real_sum_refinement (fun t ↦ (P.noise t ω).2) (fun t ↦ (F t ω).2) a b n hr]

theorem brownianAdaptedUniformGrid_mem_refinedCell {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (i : ℕ) :
    phaseEulerUniformGrid a b (n*r) i ∈
      Icc (phaseEulerUniformGrid a b n (i/r)) (phaseEulerUniformGrid a b n (i/r+1)) := by
  have h₁ : (i/r)*r ≤ i := Nat.div_mul_le_self i r
  have h₂ : i ≤ (i/r+1)*r := ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)).le
  have hMon := monotone_phaseEulerUniformGrid hab (n*r)
  exact ⟨by simpa only [phaseEulerUniformGrid_refine a b hr] using hMon h₁,
    by simpa only [phaseEulerUniformGrid_refine a b hr] using hMon h₂⟩

/-- The adapted isometry compares two arbitrary positive uniform grid
sizes on their product refinement. Only mean-square coefficient differences
are needed, rather than a samplewise common continuity modulus. -/
theorem integral_brownianAdaptedUniformSum_difference_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b η : ℝ} (hab : a ≤ b)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hDiff : ∀ i < n*m,
      (∫ ω, ((F (phaseEulerUniformGrid a b n (i/m)) ω).1 -
        (F (phaseEulerUniformGrid a b m (i/n)) ω).1)^2 +
        ((F (phaseEulerUniformGrid a b n (i/m)) ω).2 -
        (F (phaseEulerUniformGrid a b m (i/n)) ω).2)^2 ∂P.law) ≤ η) :
    (∫ ω, (brownianAdaptedUniformSum P F a b n ω -
      brownianAdaptedUniformSum P F a b m ω)^2 ∂P.law) ≤ η*(b-a) := by
  let τ := phaseEulerUniformGrid a b (n*m)
  let U (i : ℕ) := F (phaseEulerUniformGrid a b n (i/m))
  let V (i : ℕ) := F (phaseEulerUniformGrid a b m (i/n))
  let C (i : ℕ) (ω : P.Sample) := (U i ω).1-(V i ω).1
  let D (i : ℕ) (ω : P.Sample) := (U i ω).2-(V i ω).2
  have hτ := monotone_phaseEulerUniformGrid hab (n*m)
  have hUm (i : ℕ) : @Measurable _ _ (noisePast P (τ i)) _ (U i) :=
    (hF _).mono (monotone_noisePast P (brownianAdaptedUniformGrid_mem_refinedCell hab n hm i).1) le_rfl
  have hVm (i : ℕ) : @Measurable _ _ (noisePast P (τ i)) _ (V i) := by
    apply (hF _).mono (monotone_noisePast P ?_) le_rfl
    simpa only [Nat.mul_comm m n] using (brownianAdaptedUniformGrid_mem_refinedCell hab m hn i).1
  have hL (t : ℝ) : MemLp (F t) 2 P.law :=
    MemLp.of_bound ((hF t).mono (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall (hBound t))
  have hC (i : ℕ) := (hUm i).fst.sub (hVm i).fst
  have hD (i : ℕ) := (hUm i).snd.sub (hVm i).snd
  have hC₂ (i : ℕ) : MemLp (C i) 2 P.law := (hL _).fst.sub (hL _).fst
  have hD₂ (i : ℕ) : MemLp (D i) 2 P.law := (hL _).snd.sub (hL _).snd
  have hEq (ω : P.Sample) : brownianAdaptedUniformSum P F a b n ω -
      brownianAdaptedUniformSum P F a b m ω =
      ∑ i ∈ Finset.range (n*m),
        (C i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).1 +
          D i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).2) := by
    rw [brownianAdaptedUniformSum_refinement P F a b n hm ω,
      brownianAdaptedUniformSum_refinement P F a b m hn ω, Nat.mul_comm m n,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [C,D,U,V,τ]
    ring
  simp_rw [hEq]
  rw [integral_adaptedNoiseSum_sq hNoise τ hτ (n*m) C D hC hD hC₂ hD₂]
  calc
    _ ≤ ∑ i ∈ Finset.range (n*m), (τ (i+1)-τ i)*η :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hDiff i (Finset.mem_range.mp hi)) (sub_nonneg.mpr (hτ (Nat.le_succ i)))
    _ = η*(b-a) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
      simp only [τ, phaseEulerUniformGrid_last a b (Nat.mul_pos hn hm), phaseEulerUniformGrid_zero]
      ring

end SineBetaMom

end
