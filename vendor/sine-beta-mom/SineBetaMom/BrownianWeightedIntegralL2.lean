module

public import SineBetaMom.BrownianWeightedIntegralUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

private theorem weighted_sum_range_blocks (n r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n*r), f i) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range r, f (j*r+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem uniformWeightedSum_refinement {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) {r : ℕ} (hr : 0 < r) (ω : Ω) :
    brownianUniformWeightedSum B g a b n ω =
      ∑ i ∈ Finset.range (n*r), g (phaseEulerUniformGrid a b n (i/r)) *
        (B (phaseEulerUniformGrid a b (n*r) (i+1)).toNNReal ω -
         B (phaseEulerUniformGrid a b (n*r) i).toNNReal ω) := by
  let X (i : ℕ) := B (phaseEulerUniformGrid a b (n*r) i).toNNReal ω
  let u := phaseEulerUniformGrid a b n
  rw [brownianUniformWeightedSum_eq_sum_range, weighted_sum_range_blocks]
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
  have hL : X (j*r) = B (u j).toNNReal ω := by
    simp only [X, u, phaseEulerUniformGrid_refine a b hr]
  have hR : X (j*r+r) = B (u (j+1)).toNNReal ω := by
    rw [← Nat.succ_mul]
    simp only [X, u, phaseEulerUniformGrid_refine a b hr]
  rw [hL, hR]

private theorem uniformGrid_mem_refinedCell {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (i : ℕ) :
    phaseEulerUniformGrid a b (n*r) i ∈
      Icc (phaseEulerUniformGrid a b n (i/r)) (phaseEulerUniformGrid a b n (i/r+1)) := by
  have h₁ : (i/r)*r ≤ i := Nat.div_mul_le_self i r
  have h₂ : i ≤ (i/r+1)*r := by
    exact ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)).le
  have hMon := monotone_phaseEulerUniformGrid hab (n*r)
  exact ⟨by simpa only [phaseEulerUniformGrid_refine a b hr] using hMon h₁,
    by simpa only [phaseEulerUniformGrid_refine a b hr] using hMon h₂⟩

private theorem uniformWeightedSum_difference_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let t := fun i : Fin (n*m+1) => (phaseEulerUniformGrid a b (n*m) i.val).toNNReal
    let d := fun i : Fin (n*m) => g (phaseEulerUniformGrid a b n (i.val/m)) -
      g (phaseEulerUniformGrid a b m (i.val/n))
    HasLaw (fun ω => brownianUniformWeightedSum B g a b n ω -
      brownianUniformWeightedSum B g a b m ω) (gaussianReal 0 (brownianWeightedVariance t d)) μ := by
  dsimp only
  let t (i : Fin (n*m+1)) := (phaseEulerUniformGrid a b (n*m) i.val).toNNReal
  let d (i : Fin (n*m)) := g (phaseEulerUniformGrid a b n (i.val/m)) -
    g (phaseEulerUniformGrid a b m (i.val/n))
  have ht : Monotone t := fun i j hij =>
    Real.toNNReal_mono (monotone_phaseEulerUniformGrid hab (n*m) (Fin.le_iff_val_le_val.mp hij))
  refine (hasLaw_brownianWeightedSum hB ht d).congr (Eventually.of_forall fun ω => ?_)
  change brownianUniformWeightedSum B g a b n ω - brownianUniformWeightedSum B g a b m ω =
    brownianWeightedSum B t d ω
  rw [uniformWeightedSum_refinement B g a b n hm,
    uniformWeightedSum_refinement B g a b m hn, Nat.mul_comm m n, ← Finset.sum_sub_distrib]
  let f (i : ℕ) := (g (phaseEulerUniformGrid a b n (i/m)) -
        g (phaseEulerUniformGrid a b m (i/n))) *
      (B (phaseEulerUniformGrid a b (n*m) (i+1)).toNNReal ω -
       B (phaseEulerUniformGrid a b (n*m) i).toNNReal ω)
  have hEq : brownianWeightedSum B t d ω = ∑ i ∈ Finset.range (n*m), f i :=
    Fin.sum_univ_eq_sum_range f (n*m)
  rw [hEq]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (_ - _) * _
  rw [sub_mul]

private theorem integral_brownianUniformWeighted_difference_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (g : ℝ → ℝ) {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hDiff : ∀ i < n*m, |g (phaseEulerUniformGrid a b n (i/m)) -
      g (phaseEulerUniformGrid a b m (i/n))| ≤ η) :
    (∫ ω, (brownianUniformWeightedSum B g a b n ω -
      brownianUniformWeightedSum B g a b m ω)^2 ∂μ) ≤ η^2*(b-a) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let t (i : Fin (n*m+1)) := (phaseEulerUniformGrid a b (n*m) i.val).toNNReal
  let d (i : Fin (n*m)) := g (phaseEulerUniformGrid a b n (i.val/m)) -
    g (phaseEulerUniformGrid a b m (i.val/n))
  let F (ω : Ω) := brownianUniformWeightedSum B g a b n ω - brownianUniformWeightedSum B g a b m ω
  have ht : Monotone t := fun i j hij =>
    Real.toNNReal_mono (monotone_phaseEulerUniformGrid hab (n*m) (Fin.le_iff_val_le_val.mp hij))
  have hLaw : HasLaw F (gaussianReal 0 (brownianWeightedVariance t d)) μ :=
    uniformWeightedSum_difference_gaussian hB g hab hn hm
  change (∫ ω, F ω^2 ∂μ) ≤ _
  rw [← variance_of_integral_eq_zero hLaw.aemeasurable (hLaw.integral_eq.trans integral_id_gaussianReal),
    hLaw.variance_eq, variance_id_gaussianReal, coe_brownianWeightedVariance ht]
  have hPos (i : ℕ) : 0 ≤ phaseEulerUniformGrid a b (n*m) i :=
    ha.trans (by simpa only [phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid hab (n*m) (Nat.zero_le i))
  have hStep (i : Fin (n*m)) : (t i.succ : ℝ) - (t i.castSucc : ℝ) = (b-a)/((n*m : ℕ):ℝ) := by
    simp only [t, Fin.val_succ, Fin.val_castSucc, Real.coe_toNNReal _ (hPos _), phaseEulerUniformGrid_step]
  simp_rw [hStep]
  have hΔ : 0 ≤ (b-a)/((n*m : ℕ):ℝ) := by positivity
  calc
    _ ≤ ∑ _i : Fin (n*m), η^2 * ((b-a)/((n*m : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg _) (hDiff i.val i.isLt) 2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_right h hΔ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN : (((n*m : ℕ):ℝ)) ≠ 0 := by positivity
      field_simp

/-- The left sums of a continuous deterministic weight are genuinely Cauchy
in L², along all uniform mesh sizes, and their limit has the exact Gaussian law. -/
theorem exists_brownianUniformWeightedIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ I : Ω → ℝ, MemLp I 2 μ ∧ HasLaw I (gaussianReal 0
      (Real.toNNReal (∫ u in a..b, g u^2))) μ ∧
      Tendsto (fun n => eLpNorm (fun ω => brownianUniformWeightedSum B g a b n ω - I ω) 2 μ)
        atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let U := fun n => brownianUniformWeightedSum B g a b n
  have hU (n : ℕ) : MemLp (U n) 2 μ :=
    (hasLaw_brownianUniformWeightedSum hB g hab n).memLp (memLp_id_gaussianReal 2)
  let V (n : ℕ) : Lp ℝ 2 μ := (hU n).toLp (U n)
  have hC : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η := ε/(1+(b-a))
    have hη : 0 < η := div_pos hε (by linarith)
    have hη' : η^2*(b-a) < ε^2 := by
      dsimp [η]
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (1+(b-a))^2)]
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hε)
      nlinarith [sq_nonneg (b-a)]
    have hUC : UniformContinuousOn g (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    obtain ⟨d, hd, hD⟩ := (Metric.uniformContinuousOn_iff.mp hUC) (η/2) (by positivity)
    have hStep : Tendsto (fun n : ℕ => (b-a)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hStep.eventually_lt_const hd).and (eventually_gt_atTop (0:ℕ)))
    refine ⟨N, fun n hn m hm => ?_⟩
    obtain ⟨hnD, hn₀⟩ := hN n hn
    obtain ⟨hmD, hm₀⟩ := hN m hm
    have hDiff (i : ℕ) (hi : i < n*m) :
        |g (phaseEulerUniformGrid a b n (i/m)) -
          g (phaseEulerUniformGrid a b m (i/n))| ≤ η := by
      let z := phaseEulerUniformGrid a b (n*m) i
      have hiN : i/m < n := (Nat.div_lt_iff_lt_mul hm₀).mpr hi
      have hiM : i/n < m := (Nat.div_lt_iff_lt_mul hn₀).mpr (by simpa only [Nat.mul_comm m n] using hi)
      have hz := phaseEulerUniformGrid_mem_Icc hab (Nat.mul_pos hn₀ hm₀) hi.le
      have hgn := phaseEulerUniformGrid_mem_Icc hab hn₀ hiN.le
      have hgm := phaseEulerUniformGrid_mem_Icc hab hm₀ hiM.le
      have hn' : dist (phaseEulerUniformGrid a b n (i/m)) z < d :=
        (dist_phaseEulerUniformGrid_le_step (uniformGrid_mem_refinedCell hab n hm₀ i)).trans_lt hnD
      have hm' : dist (phaseEulerUniformGrid a b m (i/n)) z < d := by
        simpa only [Nat.mul_comm m n] using
          (dist_phaseEulerUniformGrid_le_step (uniformGrid_mem_refinedCell hab m hn₀ i)).trans_lt hmD
      have h₁ := hD _ hgn _ hz hn'
      have h₂ := hD _ hgm _ hz hm'
      rw [← Real.dist_eq]
      have hTri := dist_triangle_right (g (phaseEulerUniformGrid a b n (i/m)))
        (g (phaseEulerUniformGrid a b m (i/n))) (g z)
      linarith
    have hI := integral_brownianUniformWeighted_difference_sq_le hB g ha hab hn₀ hm₀ hDiff
    have hSq : dist (V n) (V m)^2 ≤ η^2*(b-a) := by
      rw [dist_eq_norm, show V n - V m = ((hU n).sub (hU m)).toLp (U n - U m) from
        ((hU n).toLp_sub (hU m)).symm, sq_norm_toLp_real]
      exact hI
    exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) (hSq.trans_lt hη')
  let L : Lp ℝ 2 μ := limUnder atTop V
  have hV : Tendsto V atTop (𝓝 L) := hC.tendsto_limUnder
  have hL : MemLp (L : Ω → ℝ) 2 μ := Lp.memLp L
  have hNorm : Tendsto (fun n => eLpNorm (U n - (L : Ω → ℝ)) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU L hL).mp (by simpa only [Lp.toLp_coeFn] using hV)
  refine ⟨L, hL, ?_, hNorm⟩
  apply hasLaw_centeredGaussian_of_tendstoInMeasure
    (fun n => hasLaw_brownianUniformWeightedSum hB g hab n)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hNorm)
  exact tendsto_brownianUniformWeightedVariance hg ha hab

end SineBetaMom

end
