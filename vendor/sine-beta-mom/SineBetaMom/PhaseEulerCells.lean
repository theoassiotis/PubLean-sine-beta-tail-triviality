module

public import SineBetaMom.PhaseEulerDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

/-- The positive-length intervals in a finite collection have disjoint
interiors. Zero-length intervals can occur at any start time. -/
def NonoverlappingTimeCells {ι : Type*} (s : Finset ι) (a b : ι → ℝ) : Prop :=
  (∀ i ∈ s, a i ≤ b i) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i ∨ a i = b i ∨ a j = b j)

/-- The increment isometry for arbitrary finite nonoverlapping intervals.
The indexing order is immaterial. -/
theorem integral_adaptedNoiseCells_sq {ι : Type*} {P : PhaseModel} (hNoise : IsBrownianNoise P)
    (s : Finset ι) {a b : ι → ℝ} (hc : NonoverlappingTimeCells s a b) {F H : ι → P.Sample → ℝ}
    (hF : ∀ i ∈ s, @Measurable P.Sample ℝ (noisePast P (a i)) _ (F i))
    (hH : ∀ i ∈ s, @Measurable P.Sample ℝ (noisePast P (a i)) _ (H i))
    (hFLp : ∀ i ∈ s, MemLp (F i) 2 P.law) (hHLp : ∀ i ∈ s, MemLp (H i) 2 P.law) :
    let D (i : ι) (ω : P.Sample) := F i ω * (noiseIncrement P (a i) (b i) ω).1 +
      H i ω * (noiseIncrement P (a i) (b i) ω).2
    MemLp (fun ω => ∑ i ∈ s, D i ω) 2 P.law ∧
      (∫ ω, (∑ i ∈ s, D i ω)^2 ∂P.law) =
        ∑ i ∈ s, (b i - a i) * (∫ ω, F i ω^2 + H i ω^2 ∂P.law) := by
  classical
  let D (i : ι) (ω : P.Sample) := F i ω * (noiseIncrement P (a i) (b i) ω).1 +
      H i ω * (noiseIncrement P (a i) (b i) ω).2
  have hLp (i : ι) (hi : i ∈ s) : MemLp (D i) 2 P.law :=
    (adapted_noiseIncrement_sq hNoise (hc.1 i hi) (hF i hi) (hH i hi) (hFLp i hi) (hHLp i hi)).1
  have hZero (i : ι) (hi : a i = b i) : D i = 0 := by
    funext ω
    simp [D, noiseIncrement, hi]
  have hCross (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : b i ≤ a j) :
      (∫ ω, (D i * D j) ω ∂P.law) = 0 := by
    have hDi : @Measurable P.Sample ℝ (noisePast P (a j)) _ (D i) := by
      have hInc := measurable_noiseIncrement_past P (hc.1 i hi) hij
      have hMono := monotone_noisePast P ((hc.1 i hi).trans hij)
      exact (((hF i hi).mono hMono le_rfl).mul hInc.fst).add
        (((hH i hi).mono hMono le_rfl).mul hInc.snd)
    have hL := (adapted_mul_noiseIncrement hNoise (hc.1 j hj)
      (hDi.mul (hF j hj)) ((hLp i hi).integrable_mul (hFLp j hj))).1
    have hR := (adapted_mul_noiseIncrement hNoise (hc.1 j hj)
      (hDi.mul (hH j hj)) ((hLp i hi).integrable_mul (hHLp j hj))).2
    have hEq (ω : P.Sample) : (D i * D j) ω =
        (D i * F j) ω * (noiseIncrement P (a j) (b j) ω).1 +
        (D i * H j) ω * (noiseIncrement P (a j) (b j) ω).2 := by
      simp only [Pi.mul_apply]
      conv_lhs => rw [show D j ω = _ from rfl]
      ring
    simp_rw [hEq]
    rw [integral_add hL.1 hR.1, hL.2, hR.2, add_zero]
  have hEntry (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      (∫ ω, (D i * D j) ω ∂P.law) =
        if i = j then (b i-a i) * (∫ ω, F i ω^2 + H i ω^2 ∂P.law) else 0 := by
    by_cases he : i = j
    · subst j
      simp only [ite_true]
      have h := (adapted_noiseIncrement_sq hNoise (hc.1 i hi) (hF i hi) (hH i hi)
        (hFLp i hi) (hHLp i hi)).2
      simpa only [Pi.mul_apply, ← pow_two] using h
    · rw [ite_eq_right he]
      rcases hc.2 i hi j hj he with h | h | h | h
      · exact hCross i j hi hj h
      · rw [mul_comm]
        exact hCross j i hj hi h
      · simp [hZero i h]
      · simp [hZero j h]
  refine ⟨memLp_finsetSum s hLp, ?_⟩
  let V (i : ι) (ω : P.Sample) := ∑ j ∈ s, (D i * D j) ω
  have hV (i : ι) (hi : i ∈ s) : Integrable (V i) P.law :=
    integrable_finsetSum s fun j hj => (hLp i hi).integrable_mul (hLp j hj)
  have hSquare (ω : P.Sample) : (∑ i ∈ s, D i ω)^2 = ∑ i ∈ s, V i ω := by
    rw [pow_two, Finset.sum_mul_sum]
    rfl
  change (∫ ω, (∑ i ∈ s, D i ω)^2 ∂P.law) = _
  simp_rw [hSquare]
  rw [integral_finsetSum _ hV]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ ω, ∑ j ∈ s, (D i * D j) ω ∂P.law) = _
  rw [integral_finsetSum _ (fun j hj => (hLp i hi).integrable_mul (hLp j hj))]
  exact (Finset.sum_congr rfl fun j hj => hEntry i j hi hj).trans (by simp [hi])

/-- A mean-square bound for two sums of frozen Euler steps over
nonoverlapping cells, expressed in terms of sine and cosine differences. -/
theorem integral_phaseEulerFrozen_difference_cells_sq_le {ι : Type*} {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral : ℝ}
    (s : Finset ι) {a b : ι → ℝ} (hc : NonoverlappingTimeCells s a b)
    {U V : ι → P.Sample → ℝ}
    (hU : ∀ i ∈ s, @Measurable P.Sample ℝ (noisePast P (a i)) _ (U i))
    (hV : ∀ i ∈ s, @Measurable P.Sample ℝ (noisePast P (a i)) _ (V i)) :
    let L := ∑ i ∈ s, (b i - a i)
    let F (i : ι) (ω : P.Sample) := Real.cos (U i ω) - Real.cos (V i ω)
    let H (i : ι) (ω : P.Sample) := Real.sin (U i ω) - Real.sin (V i ω)
    (∫ ω, (∑ i ∈ s, (phaseEulerStep P β δ spectral (a i) (b i) (U i ω) ω -
      phaseEulerStep P β δ spectral (a i) (b i) (V i ω) ω))^2 ∂P.law) ≤
      2 * (δ^2 * L + 1) * ∑ i ∈ s, (b i - a i) * (∫ ω, F i ω^2 + H i ω^2 ∂P.law) := by
  let h (i : ι) := b i - a i
  let L := ∑ i ∈ s, h i
  let F (i : ι) (ω : P.Sample) := Real.cos (U i ω) - Real.cos (V i ω)
  let H (i : ι) (ω : P.Sample) := Real.sin (U i ω) - Real.sin (V i ω)
  let I (i : ι) := noiseIncrement P (a i) (b i)
  let N (ω : P.Sample) := ∑ i ∈ s, (F i ω * (I i ω).1 + H i ω * (I i ω).2)
  let D (ω : P.Sample) := -δ * ∑ i ∈ s, h i * H i ω
  let Q := ∑ i ∈ s, h i * (∫ ω, F i ω^2 + H i ω^2 ∂P.law)
  have hh (i : ι) (hi : i ∈ s) : 0 ≤ h i := sub_nonneg.mpr (hc.1 i hi)
  have hL : 0 ≤ L := Finset.sum_nonneg hh
  have hFm (i : ι) (hi : i ∈ s) : @Measurable P.Sample ℝ (noisePast P (a i)) _ (F i) :=
    (Real.continuous_cos.measurable.comp (hU i hi)).sub (Real.continuous_cos.measurable.comp (hV i hi))
  have hHm (i : ι) (hi : i ∈ s) : @Measurable P.Sample ℝ (noisePast P (a i)) _ (H i) :=
    (Real.continuous_sin.measurable.comp (hU i hi)).sub (Real.continuous_sin.measurable.comp (hV i hi))
  have hF2 (i : ι) (hi : i ∈ s) : MemLp (F i) 2 P.law :=
    (memLp_bounded_cos (μ := P.law) ((hU i hi).mono (noisePast_le_space hNoise _) le_rfl)).sub
      (memLp_bounded_cos ((hV i hi).mono (noisePast_le_space hNoise _) le_rfl))
  have hH2 (i : ι) (hi : i ∈ s) : MemLp (H i) 2 P.law :=
    (memLp_bounded_sin (μ := P.law) ((hU i hi).mono (noisePast_le_space hNoise _) le_rfl)).sub
      (memLp_bounded_sin ((hV i hi).mono (noisePast_le_space hNoise _) le_rfl))
  have hNL : MemLp N 2 P.law ∧ (∫ ω, N ω^2 ∂P.law) = Q :=
    integral_adaptedNoiseCells_sq hNoise s hc hFm hHm hF2 hH2
  have hDL : MemLp D 2 P.law :=
    (memLp_finsetSum s (fun i hi => (hH2 i hi).const_mul (h i))).const_mul (-δ)
  have hMoment (i : ι) (hi : i ∈ s) :
      (∫ ω, H i ω^2 ∂P.law) ≤ ∫ ω, F i ω^2 + H i ω^2 ∂P.law :=
    integral_mono (hH2 i hi).integrable_sq ((hF2 i hi).integrable_sq.add (hH2 i hi).integrable_sq)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  have hDE : (∫ ω, D ω^2 ∂P.law) ≤ δ^2 * L * Q := by
    have hW (ω : P.Sample) : (∑ i ∈ s, h i * H i ω)^2 ≤ L * ∑ i ∈ s, h i * H i ω^2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hh
        (fun i hi => mul_nonneg (hh i hi) (sq_nonneg _)) (fun i _ => by rw [mul_pow]; exact le_of_eq (by ring))
    have hEach (i : ι) (hi : i ∈ s) : Integrable (fun ω => h i * H i ω^2) P.law :=
      (hH2 i hi).integrable_sq.const_mul _
    calc
      _ ≤ ∫ ω, (δ^2 * L) * ∑ i ∈ s, h i * H i ω^2 ∂P.law := by
        apply integral_mono hDL.integrable_sq ((integrable_finsetSum s hEach).const_mul _)
        intro ω
        change (-δ * ∑ i ∈ s, h i * H i ω)^2 ≤ δ^2 * L * ∑ i ∈ s, h i * H i ω^2
        rw [mul_pow, neg_sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hW ω) (sq_nonneg δ)
      _ = (δ^2 * L) * ∑ i ∈ s, h i * (∫ ω, H i ω^2 ∂P.law) := by
        rw [integral_const_mul, integral_finsetSum _ hEach]
        congr 1
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hMoment i hi) (hh i hi))
        (mul_nonneg (sq_nonneg _) hL)
  have hEq (ω : P.Sample) :
      (∑ i ∈ s, (phaseEulerStep P β δ spectral (a i) (b i) (U i ω) ω -
        phaseEulerStep P β δ spectral (a i) (b i) (V i ω) ω)) = D ω + N ω := by
    simp only [D, N, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phaseEulerStep, h, F, H, I]
    ring
  dsimp only
  simp_rw [hEq]
  calc
    _ ≤ 2 * ((∫ ω, D ω^2 ∂P.law) + (∫ ω, N ω^2 ∂P.law)) := integral_sq_add_le_of_memLp hDL hNL.1
    _ ≤ 2 * (δ^2 * L * Q + Q) :=
      mul_le_mul_of_nonneg_left (add_le_add hDE hNL.2.le) (by norm_num)
    _ = _ := by change _ = 2 * (δ^2 * L + 1) * Q; ring

end SineBetaMom

end
