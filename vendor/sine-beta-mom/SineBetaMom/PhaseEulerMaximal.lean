module

public import SineBetaMom.PhaseEulerDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- A prefix of the noise sum on a deterministic partition. -/
noncomputable def phaseEulerNoisePrefix (P : PhaseModel) (τ : ℕ → ℝ)
    (F H : ℕ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range n, (F i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).1 +
    H i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).2)

theorem phaseEulerNoisePrefix_memLp {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {τ : ℕ → ℝ} (hτ : Monotone τ) {F H : ℕ → P.Sample → ℝ}
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (F j))
    (hH : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (H j))
    (hFL2 : ∀ j, MemLp (F j) 2 P.law) (hHL2 : ∀ j, MemLp (H j) 2 P.law) (n : ℕ) :
    MemLp (phaseEulerNoisePrefix P τ F H n) 2 P.law :=
  memLp_finsetSum _ fun j _ =>
    (adapted_noiseIncrement_sq hNoise (hτ (Nat.le_succ j)) (hF j) (hH j) (hFL2 j) (hHL2 j)).1

theorem measurable_phaseEulerNoisePrefix_past {P : PhaseModel}
    {τ : ℕ → ℝ} (hτ : Monotone τ) {F H : ℕ → P.Sample → ℝ}
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (F j))
    (hH : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (H j)) (n : ℕ) :
    @Measurable P.Sample ℝ (noisePast P (τ n)) _ (phaseEulerNoisePrefix P τ F H n) := by
  let : MeasurableSpace P.Sample := noisePast P (τ n)
  unfold phaseEulerNoisePrefix
  apply Finset.measurable_sum
  intro i hi
  have hn := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hI := measurable_noiseIncrement_past P (hτ (Nat.le_succ i)) (hτ hn)
  have hiPast := monotone_noisePast P (hτ ((Nat.le_succ i).trans hn))
  exact (((hF i).mono hiPast le_rfl).mul hI.fst).add (((hH i).mono hiPast le_rfl).mul hI.snd)

theorem measure_abs_ge_le_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal (∫ ω, X ω^2 ∂μ) / ENNReal.ofReal (ε^2) := by
  have hSet : {ω | ε ≤ |X ω|} =
      {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal (X ω^2)} := by
    ext ω
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← sq_abs (X ω)]
    exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)).symm
  have h0 : ENNReal.ofReal (ε^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  rw [hSet, ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg (X ω))]
  exact meas_ge_le_lintegral_div ((hX.aemeasurable.pow_const 2).ennreal_ofReal) h0 ENNReal.ofReal_ne_top

/-- Finite maximal bound for adapted noise sums. Stopping at the first
threshold hit preserves the exact isometry. -/
theorem measure_phaseEulerNoisePrefix_maximal_le {P : PhaseModel}
    (hNoise : IsBrownianNoise P) {τ : ℕ → ℝ} (hτ : Monotone τ)
    {F H : ℕ → P.Sample → ℝ}
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (F j))
    (hH : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) _ (H j))
    (hFL2 : ∀ j, MemLp (F j) 2 P.law) (hHL2 : ∀ j, MemLp (H j) 2 P.law)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.law {ω | ∃ j ≤ n, ε ≤ |phaseEulerNoisePrefix P τ F H j ω|} ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, (τ (i+1)-τ i) *
        (∫ ω, F i ω^2 + H i ω^2 ∂P.law)) / ENNReal.ofReal (ε^2) := by
  classical
  let S := phaseEulerNoisePrefix P τ F H
  let A (i : ℕ) := {ω | ∀ j ≤ i, |S j ω| < ε}
  have hA (i : ℕ) : @MeasurableSet P.Sample (noisePast P (τ i)) (A i) := by
    have hEq : A i = ⋂ j : Set.Iic i, {ω | |S j.val ω| < ε} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j,hj⟩⟩
    rw [hEq]
    apply @MeasurableSet.iInter _ _ (noisePast P (τ i)) _ _
    intro j
    let : MeasurableSpace P.Sample := noisePast P (τ i)
    have hm := (measurable_phaseEulerNoisePrefix_past hτ hF hH j.val).mono
      (monotone_noisePast P (hτ j.property)) le_rfl
    exact measurableSet_lt (continuous_abs.measurable.comp hm) measurable_const
  let G (i : ℕ) := (A i).indicator (F i)
  let J (i : ℕ) := (A i).indicator (H i)
  let T := phaseEulerNoisePrefix P τ G J
  have hG (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (G i) :=
    (hF i).indicator (hA i)
  have hJ (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (J i) :=
    (hH i).indicator (hA i)
  have hGL2 (i : ℕ) : MemLp (G i) 2 P.law :=
    (hFL2 i).indicator ((noisePast_le_space hNoise _ _ (hA i)).nullMeasurableSet)
  have hJL2 (i : ℕ) : MemLp (J i) 2 P.law :=
    (hHL2 i).indicator ((noisePast_le_space hNoise _ _ (hA i)).nullMeasurableSet)
  have hT : MemLp (T n) 2 P.law := phaseEulerNoisePrefix_memLp hNoise hτ hG hJ hGL2 hJL2 n
  have hHit : {ω | ∃ j ≤ n, ε ≤ |S j ω|} ⊆ {ω | ε ≤ |T n ω|} := by
    intro ω hω
    obtain ⟨j₀, hj₀, hJ₀⟩ := hω
    let p (j : ℕ) := ε ≤ |S j ω|
    have hp : ∃ j, p j := ⟨j₀, hJ₀⟩
    let j := Nat.find hp
    have hJj : ε ≤ |S j ω| := Nat.find_spec hp
    have hjn : j ≤ n := (Nat.find_min' hp (show p j₀ from hJ₀)).trans hj₀
    have hPre (i : ℕ) (hi : i < j) : ω ∈ A i := by
      intro k hk
      exact lt_of_not_ge (Nat.find_min hp (hk.trans_lt hi))
    have hPost (i : ℕ) (hi : j ≤ i) : ω ∉ A i := by
      intro hω
      exact (not_lt_of_ge hJj) (hω j hi)
    have hEq : T n ω = S j ω := by
      unfold T S phaseEulerNoisePrefix
      let W (i : ℕ) := G i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).1 +
        J i ω * (noiseIncrement P (τ i) (τ (i+1)) ω).2
      change (∑ i ∈ Finset.range n, W i) = _
      calc
        _ = ∑ i ∈ Finset.range j, W i := by
          symm
          apply Finset.sum_subset (Finset.range_mono hjn)
          intro i _ hi
          have hi' := hPost i (le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
          simp only [W, G, J, indicator_of_notMem hi', zero_mul, add_zero]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hωi := hPre i (Finset.mem_range.mp hi)
          simp only [W, G, J, indicator_of_mem hωi]
    change ε ≤ |T n ω|
    rw [hEq]
    exact hJj
  have hPast (i : ℕ) :
      (∫ ω, G i ω^2 + J i ω^2 ∂P.law) ≤ ∫ ω, F i ω^2 + H i ω^2 ∂P.law := by
    apply integral_mono ((hGL2 i).integrable_sq.add (hJL2 i).integrable_sq)
      ((hFL2 i).integrable_sq.add (hHL2 i).integrable_sq)
    intro ω
    change G i ω^2 + J i ω^2 ≤ F i ω^2 + H i ω^2
    by_cases hi : ω ∈ A i
    · simp only [G, J, indicator_of_mem hi, le_refl]
    · simp only [G, J, indicator_of_notMem hi, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV : (∫ ω, T n ω^2 ∂P.law) ≤
      ∑ i ∈ Finset.range n, (τ (i+1)-τ i) * (∫ ω, F i ω^2 + H i ω^2 ∂P.law) := by
    calc
      _ = ∑ i ∈ Finset.range n, (τ (i+1)-τ i) * (∫ ω, G i ω^2 + J i ω^2 ∂P.law) :=
        integral_adaptedNoiseSum_sq hNoise τ hτ n G J hG hJ hGL2 hJL2
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hPast i) (sub_nonneg.mpr (hτ (Nat.le_succ i)))
  exact (measure_mono hHit).trans ((measure_abs_ge_le_of_memLp hT hε).trans
    (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hV) le_rfl))

/-- The finite maximum of a frozen-phase difference is controlled by
the accumulated mean-square error of its frozen coefficients. -/
theorem measure_phaseEulerFrozenPrefix_maximal_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ)
    {U V : ℕ → P.Sample → ℝ}
    (hU : ∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (U i))
    (hV : ∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (V i))
    (hUV : ∀ i, MemLp (fun ω => U i ω - V i ω) 2 P.law)
    {ε : ℝ} (hε : 0 < ε) :
    P.law {ω | ∃ j ≤ n, ε ≤ |∑ i ∈ Finset.range j,
      (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω -
        phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (V i ω) ω)|} ≤
      ENNReal.ofReal ((δ^2 * (τ n - τ 0) + 2) *
        ∑ i ∈ Finset.range n, (τ (i+1)-τ i) * (∫ ω, (U i ω - V i ω)^2 ∂P.law)) /
          ENNReal.ofReal ((ε/2)^2) := by
  let h (i : ℕ) := τ (i+1) - τ i
  let L := τ n - τ 0
  let F (i : ℕ) (ω : P.Sample) := Real.cos (U i ω) - Real.cos (V i ω)
  let H (i : ℕ) (ω : P.Sample) := Real.sin (U i ω) - Real.sin (V i ω)
  let N := phaseEulerNoisePrefix P τ F H
  let D (j : ℕ) (ω : P.Sample) := -δ * ∑ i ∈ Finset.range j, h i * H i ω
  let B (ω : P.Sample) := (δ^2 * L) * ∑ i ∈ Finset.range n, h i * H i ω^2
  let Q (i : ℕ) := ∫ ω, (U i ω - V i ω)^2 ∂P.law
  let Qsum := ∑ i ∈ Finset.range n, h i * Q i
  let e := ε/2
  have he : 0 < e := half_pos hε
  have hh (i : ℕ) : 0 ≤ h i := sub_nonneg.mpr (hτ (Nat.le_succ i))
  have hL : 0 ≤ L := sub_nonneg.mpr (hτ (Nat.zero_le _))
  have hQ : 0 ≤ Qsum := Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (integral_nonneg fun _ => sq_nonneg _)
  have hFm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (F i) :=
    (Real.continuous_cos.measurable.comp (hU i)).sub (Real.continuous_cos.measurable.comp (hV i))
  have hHm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (H i) :=
    (Real.continuous_sin.measurable.comp (hU i)).sub (Real.continuous_sin.measurable.comp (hV i))
  have hF2 (i : ℕ) : MemLp (F i) 2 P.law :=
    (memLp_bounded_cos (μ := P.law) ((hU i).mono (noisePast_le_space hNoise _) le_rfl)).sub
      (memLp_bounded_cos ((hV i).mono (noisePast_le_space hNoise _) le_rfl))
  have hH2 (i : ℕ) : MemLp (H i) 2 P.law :=
    (memLp_bounded_sin (μ := P.law) ((hU i).mono (noisePast_le_space hNoise _) le_rfl)).sub
      (memLp_bounded_sin ((hV i).mono (noisePast_le_space hNoise _) le_rfl))
  have hFq (i : ℕ) : (∫ ω, F i ω^2 ∂P.law) ≤ Q i :=
    integral_mono (hF2 i).integrable_sq (hUV i).integrable_sq fun ω =>
      sq_le_sq.mpr (Real.abs_cos_sub_cos_le _ _)
  have hHq (i : ℕ) : (∫ ω, H i ω^2 ∂P.law) ≤ Q i :=
    integral_mono (hH2 i).integrable_sq (hUV i).integrable_sq fun ω =>
      sq_le_sq.mpr (Real.abs_sin_sub_sin_le _ _)
  have hNoiseQ : (∑ i ∈ Finset.range n, h i * (∫ ω, F i ω^2 + H i ω^2 ∂P.law)) ≤ 2 * Qsum := by
    unfold Qsum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show (∫ ω, F i ω^2 + H i ω^2 ∂P.law) = _ from
      integral_add (hF2 i).integrable_sq (hH2 i).integrable_sq]
    calc
      _ ≤ h i * (Q i + Q i) := mul_le_mul_of_nonneg_left (add_le_add (hFq i) (hHq i)) (hh i)
      _ = _ := by ring
  have hB0 (ω : P.Sample) : 0 ≤ B ω :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hL)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _))
  have hEach (i : ℕ) : Integrable (fun ω => h i * H i ω^2) P.law :=
    (hH2 i).integrable_sq.const_mul (h i)
  have hB : Integrable B P.law := (integrable_finsetSum _ (fun i _ => hEach i)).const_mul _
  have hBQ : (∫ ω, B ω ∂P.law) ≤ δ^2 * L * Qsum := by
    unfold B Qsum
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hEach i)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg δ) hL)
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hHq i) (hh i)
  have hD (j : ℕ) (hj : j ≤ n) (ω : P.Sample) : D j ω^2 ≤ B ω := by
    have hW := sq_weighted_grid_sum_le j hh (fun i => H i ω)
    have hSum : (∑ i ∈ Finset.range j, h i) ≤ L := by
      rw [show (∑ i ∈ Finset.range j, h i) = τ j - τ 0 from Finset.sum_range_sub τ j]
      exact sub_le_sub_right (hτ hj) _
    have hBound : (∑ i ∈ Finset.range j, h i * H i ω^2) ≤
        ∑ i ∈ Finset.range n, h i * H i ω^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i _ _ =>
        mul_nonneg (hh i) (sq_nonneg _)
    have hPos : 0 ≤ ∑ i ∈ Finset.range j, h i * H i ω^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    change (-δ * ∑ i ∈ Finset.range j, h i * H i ω)^2 ≤ _
    rw [mul_pow, neg_sq]
    exact (mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul hSum hBound hPos hL))
      (sq_nonneg δ)).trans_eq (by unfold B; ring)
  have hEq (j : ℕ) (ω : P.Sample) :
      (∑ i ∈ Finset.range j, (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω -
        phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (V i ω) ω)) = D j ω + N j ω := by
    simp only [D, N, phaseEulerNoisePrefix, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phaseEulerStep, h, F, H]
    ring
  have hBad : {ω | ∃ j ≤ n, ε ≤ |∑ i ∈ Finset.range j,
      (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω -
        phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (V i ω) ω)|} ⊆
      {ω | e^2 ≤ B ω} ∪ {ω | ∃ j ≤ n, e ≤ |N j ω|} := by
    intro ω hω
    obtain ⟨j, hj, hSep⟩ := hω
    rw [hEq] at hSep
    by_cases hDJ : e ≤ |D j ω|
    · have hs : e^2 ≤ D j ω^2 := sq_le_sq.mpr (by rwa [abs_of_pos he])
      exact Or.inl (hs.trans (hD j hj ω))
    · refine Or.inr ⟨j,hj, ?_⟩
      have h := hSep.trans (abs_add_le (D j ω) (N j ω))
      have hDJ' := lt_of_not_ge hDJ
      dsimp only [e] at hDJ' ⊢
      linarith
  have hDriftEvent : P.law {ω | e^2 ≤ B ω} ≤
      ENNReal.ofReal (δ^2 * L * Qsum) / ENNReal.ofReal (e^2) := by
    have hS : {ω | e^2 ≤ B ω} = {ω | ENNReal.ofReal (e^2) ≤ ENNReal.ofReal (B ω)} := by
      ext ω
      simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (hB0 ω)]
    rw [hS]
    have h := meas_ge_le_lintegral_div hB.aemeasurable.ennreal_ofReal
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).ne' ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal hB (Eventually.of_forall hB0)] at h
    exact h.trans (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hBQ) le_rfl)
  have hNoiseEvent : P.law {ω | ∃ j ≤ n, e ≤ |N j ω|} ≤
      ENNReal.ofReal (2 * Qsum) / ENNReal.ofReal (e^2) :=
    (measure_phaseEulerNoisePrefix_maximal_le hNoise hτ hFm hHm hF2 hH2 n he).trans
      (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hNoiseQ) le_rfl)
  calc
    _ ≤ P.law {ω | e^2 ≤ B ω} + P.law {ω | ∃ j ≤ n, e ≤ |N j ω|} :=
      (measure_mono hBad).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ^2 * L * Qsum) / ENNReal.ofReal (e^2) +
        ENNReal.ofReal (2 * Qsum) / ENNReal.ofReal (e^2) := add_le_add hDriftEvent hNoiseEvent
    _ = _ := by
      rw [← ENNReal.add_div, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      unfold L Qsum
      ring

end SineBetaMom

end
