module

public import SineBetaMom.BrownianQuadraticMeshMoments
public import SineBetaMom.PhaseEulerUniform
import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SineBetaMom

/-- Finite raw-past isometry for any of the three centered quadratic
features, with the squared width in place of the Brownian width. -/
theorem brownianQuadraticMesh_memLp_and_integral_sq {P : PhaseModel} (hP : IsBrownianNoise P)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (i : Fin 3) (F : ℕ → P.Sample → ℝ)
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (t j)) _ (F j))
    (hFL : ∀ j, MemLp (F j) 2 P.law) :
    MemLp (fun ω => ∑ j ∈ Finset.range n, F j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω)) 2 P.law ∧
    (∫ ω, (∑ j ∈ Finset.range n, F j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω))^2 ∂P.law) =
      ∑ j ∈ Finset.range n, (t (j+1)-t j)^2 * brownianQuadraticVariance i *
        (∫ ω, (F j ω)^2 ∂P.law) := by
  classical
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let Q (j : ℕ) (ω : P.Sample) :=
    brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω)
  let D (j : ℕ) (ω : P.Sample) := F j ω * Q j ω
  have hQ j := brownianQuadraticFeature_increment_moments hP (ht (Nat.le_succ j)) i
  have hStep (j : ℕ) : MemLp (D j) 2 P.law ∧ (∫ ω, (D j ω)^2 ∂P.law) =
      (t (j+1)-t j)^2 * brownianQuadraticVariance i * (∫ ω, (F j ω)^2 ∂P.law) := by
    have hmF := (hF j).mono (noisePast_le_space hP (t j)) le_rfl
    have hmI : Measurable (noiseIncrement P (t j) (t (j+1))) := (hP.1 _).sub (hP.1 _)
    have hmQ : Measurable (Q j) := (measurable_brownianQuadraticFeature i _).comp hmI
    have hInd := (indepFun_noiseIncrement_of_adapted hP (ht (Nat.le_succ j))
      ((hF j).pow_const (2 : ℕ))).comp measurable_id
      ((measurable_brownianQuadraticFeature i (t (j+1)-t j)).pow_const (2 : ℕ))
    have hFI := (hFL j).integrable_sq
    have hQI := (hQ j).1.integrable_sq
    have hInt : Integrable (fun ω => (F j ω)^2 * (Q j ω)^2) P.law := hInd.integrable_mul hFI hQI
    have hEq : (fun ω => (D j ω)^2) = fun ω => (F j ω)^2 * (Q j ω)^2 := by
      funext ω
      exact mul_pow _ _ _
    refine ⟨(memLp_two_iff_integrable_sq (hmF.mul hmQ).aestronglyMeasurable).mpr (hEq.symm ▸ hInt), ?_⟩
    rw [hEq]
    have hProd := hInd.integral_fun_mul_eq_mul_integral hFI.aestronglyMeasurable hQI.aestronglyMeasurable
    change (∫ ω, (F j ω)^2 * (Q j ω)^2 ∂P.law) =
      (∫ ω, (F j ω)^2 ∂P.law) * (∫ ω, (Q j ω)^2 ∂P.law) at hProd
    rw [hProd, (hQ j).2.2, mul_comm (∫ ω, (F j ω)^2 ∂P.law)]
  have hOff {j k : ℕ} (hj : j < k) : (∫ ω, D j ω * D k ω ∂P.law) = 0 := by
    have hPast : @Measurable P.Sample ℝ (noisePast P (t k)) _ (D j) := by
      have hInc := measurable_noiseIncrement_past P (ht (Nat.le_succ j)) (ht hj)
      have hCoeff := (hF j).mono (monotone_noisePast P (ht hj.le)) le_rfl
      exact hCoeff.mul ((measurable_brownianQuadraticFeature i _).comp hInc)
    have hProdI := (hStep j).1.integrable_mul (hFL k)
    have hQI := (hQ k).1.integrable (by norm_num)
    have hInd := (indepFun_noiseIncrement_of_adapted hP (ht (Nat.le_succ k))
      (hPast.mul (hF k))).comp measurable_id (measurable_brownianQuadraticFeature i (t (k+1)-t k))
    have hProd := hInd.integral_fun_mul_eq_mul_integral hProdI.aestronglyMeasurable hQI.aestronglyMeasurable
    change (∫ ω, (D j ω * F k ω) * Q k ω ∂P.law) =
      (∫ ω, D j ω * F k ω ∂P.law) * (∫ ω, Q k ω ∂P.law) at hProd
    rw [(hQ k).2.1, mul_zero] at hProd
    simpa only [mul_assoc, D] using hProd
  have hEntry (j k : ℕ) : (∫ ω, (D j * D k) ω ∂P.law) =
      if j = k then (t (j+1)-t j)^2 * brownianQuadraticVariance i *
        (∫ ω, (F j ω)^2 ∂P.law) else 0 := by
    rcases lt_trichotomy j k with hj | rfl | hk
    · rw [ite_eq_right hj.ne]
      exact hOff hj
    · rw [ite_eq_left rfl]
      simpa only [Pi.mul_apply, ← pow_two] using (hStep j).2
    · rw [ite_eq_right hk.ne', mul_comm (D j) (D k)]
      exact hOff hk
  let V (j : ℕ) (ω : P.Sample) := ∑ k ∈ Finset.range n, (D j * D k) ω
  have hV (j : ℕ) : Integrable (V j) P.law :=
    integrable_finsetSum _ fun k _ => (hStep j).1.integrable_mul (hStep k).1
  have hSquare (ω : P.Sample) : (∑ j ∈ Finset.range n, D j ω)^2 =
      ∑ j ∈ Finset.range n, V j ω := by
    rw [pow_two, Finset.sum_mul_sum]
    rfl
  refine ⟨memLp_finsetSum _ (fun j _ => (hStep j).1), ?_⟩
  change (∫ ω, (∑ j ∈ Finset.range n, D j ω)^2 ∂P.law) = _
  simp_rw [hSquare]
  rw [integral_finsetSum _ (fun j _ => hV j)]
  apply Finset.sum_congr rfl
  intro j hj
  change (∫ ω, ∑ k ∈ Finset.range n, (D j * D k) ω ∂P.law) = _
  rw [integral_finsetSum _ (fun k _ => (hStep j).1.integrable_mul (hStep k).1)]
  simp_rw [hEntry]
  simp [hj]

theorem integral_brownianQuadraticMesh_sq {P : PhaseModel} (hP : IsBrownianNoise P)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (i : Fin 3) (F : ℕ → P.Sample → ℝ)
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (t j)) _ (F j))
    (hFL : ∀ j, MemLp (F j) 2 P.law) :
    (∫ ω, (∑ j ∈ Finset.range n, F j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω))^2 ∂P.law) =
      ∑ j ∈ Finset.range n, (t (j+1)-t j)^2 * brownianQuadraticVariance i *
        (∫ ω, (F j ω)^2 ∂P.law) :=
  (brownianQuadraticMesh_memLp_and_integral_sq hP t ht n i F hF hFL).2

/-- Uniformly bounded adapted coefficients give a constant times the sum
of squared mesh widths. -/
theorem integral_brownianQuadraticMesh_sq_le {P : PhaseModel} (hP : IsBrownianNoise P)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (i : Fin 3) (F : ℕ → P.Sample → ℝ)
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (t j)) _ (F j))
    {M : ℝ} (hB : ∀ j, ∀ᵐ ω ∂P.law, ‖F j ω‖ ≤ M) :
    (∫ ω, (∑ j ∈ Finset.range n, F j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω))^2 ∂P.law) ≤
      ∑ j ∈ Finset.range n, (t (j+1)-t j)^2 * brownianQuadraticVariance i * M^2 := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  have hFL (j : ℕ) : MemLp (F j) 2 P.law :=
    MemLp.of_bound ((hF j).mono (noisePast_le_space hP _) le_rfl).aestronglyMeasurable M (hB j)
  rw [integral_brownianQuadraticMesh_sq hP t ht n i F hF hFL]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (brownianQuadraticVariance_nonneg i))
  calc
    (∫ ω, (F j ω)^2 ∂P.law) ≤ ∫ _ : P.Sample, M^2 ∂P.law := by
      apply integral_mono_ae (hFL j).integrable_sq (integrable_const _)
      filter_upwards [hB j] with ω hω
      rw [Real.norm_eq_abs] at hω
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
    _ = M^2 := by simp

/-- All three centered quadratic terms at once, with independent choices of
bounded adapted coefficients. -/
theorem integral_brownianQuadraticMesh_all_sq_le {P : PhaseModel} (hP : IsBrownianNoise P)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (F : Fin 3 → ℕ → P.Sample → ℝ)
    (hF : ∀ i j, @Measurable P.Sample ℝ (noisePast P (t j)) _ (F i j))
    {M : ℝ} (hB : ∀ i j, ∀ᵐ ω ∂P.law, ‖F i j ω‖ ≤ M) :
    (∫ ω, (∑ j ∈ Finset.range n, ∑ i : Fin 3, F i j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω))^2 ∂P.law) ≤
      3 * ∑ i : Fin 3, ∑ j ∈ Finset.range n, (t (j+1)-t j)^2 * brownianQuadraticVariance i * M^2 := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let X (i : Fin 3) (ω : P.Sample) := ∑ j ∈ Finset.range n, F i j ω *
    brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω)
  have hFL (i : Fin 3) (j : ℕ) : MemLp (F i j) 2 P.law :=
    MemLp.of_bound ((hF i j).mono (noisePast_le_space hP _) le_rfl).aestronglyMeasurable M (hB i j)
  have hX (i : Fin 3) : MemLp (X i) 2 P.law :=
    (brownianQuadraticMesh_memLp_and_integral_sq hP t ht n i (F i) (hF i) (hFL i)).1
  have hSwap (ω : P.Sample) : (∑ j ∈ Finset.range n, ∑ i : Fin 3, F i j ω *
      brownianQuadraticFeature i (t (j+1)-t j) (noiseIncrement P (t j) (t (j+1)) ω)) =
      ∑ i : Fin 3, X i ω := Finset.sum_comm
  simp_rw [hSwap]
  have hXL : MemLp (fun ω => ∑ i : Fin 3, X i ω) 2 P.law := memLp_finsetSum _ (fun i _ => hX i)
  have hXI : Integrable (fun ω => ∑ i : Fin 3, (X i ω)^2) P.law :=
    integrable_finsetSum _ (fun i _ => (hX i).integrable_sq)
  calc
    (∫ ω, (∑ i : Fin 3, X i ω)^2 ∂P.law) ≤ ∫ ω, 3 * ∑ i : Fin 3, (X i ω)^2 ∂P.law := by
      apply integral_mono hXL.integrable_sq (hXI.const_mul 3)
      intro ω
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (X 0 ω - X 1 ω), sq_nonneg (X 1 ω - X 2 ω),
        sq_nonneg (X 2 ω - X 0 ω)]
    _ = 3 * ∑ i : Fin 3, ∫ ω, (X i ω)^2 ∂P.law := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hX i).integrable_sq)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => integral_brownianQuadraticMesh_sq_le hP t ht n i (F i) (hF i) (hB i)

/-- The centered second-order terms tend to zero in mean square on the
uniform time grids of the raw phase equation. The coefficients can vary
with the grid, with a common bound. -/
theorem tendsto_integral_brownianQuadraticMesh_uniform_sq {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (F : ℕ → Fin 3 → ℕ → P.Sample → ℝ)
    (hF : ∀ n i j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _
      (F n i j)) {M : ℝ} (hB : ∀ n i j, ∀ᵐ ω ∂P.law, ‖F n i j ω‖ ≤ M) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ j ∈ Finset.range n, ∑ i : Fin 3,
      F n i j ω * brownianQuadraticFeature i ((b-a)/(n : ℝ))
        (noiseIncrement P (phaseEulerUniformGrid a b n j)
          (phaseEulerUniformGrid a b n (j+1)) ω))^2 ∂P.law) atTop (𝓝 0) := by
  let C := 3 * (∑ i : Fin 3, brownianQuadraticVariance i * M^2) * (b-a)^2
  have hC : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  have hBound := integral_brownianQuadraticMesh_all_sq_le hP
    (phaseEulerUniformGrid a b n) (monotone_phaseEulerUniformGrid hab n) n (F n) (hF n) (hB n)
  simp only [phaseEulerUniformGrid_step] at hBound
  refine hBound.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hFactor (i : Fin 3) :
      (n : ℝ) * (((b-a)/(n : ℝ))^2 * brownianQuadraticVariance i * M^2) =
        ((b-a)^2 / (n : ℝ)) * (brownianQuadraticVariance i * M^2) := by
    field_simp
  simp_rw [hFactor, ← Finset.mul_sum]
  dsimp [C]
  ring

end SineBetaMom

end
