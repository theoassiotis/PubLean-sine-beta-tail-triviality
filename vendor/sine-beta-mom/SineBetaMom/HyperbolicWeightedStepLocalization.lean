module

public import SineBetaMom.HyperbolicWeightedStepMesh
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- A predictable horizontal error sum tends to zero when the coefficients
have a common almost surely finite envelope across all active mesh cells. -/
theorem tendstoInMeasure_hyperbolicWeightedStepError_weighted_of_ae_bounded
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {a b c : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P c J)
    (F : ℕ → ℕ → P.Sample → ℝ)
    (hF : ∀ n j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _ (F n j))
    (hBound : ∀ᵐ ω ∂P.law, ∃ R : ℝ, ∀ n j : ℕ, j < n → |F n j ω| ≤ R) :
    TendstoInMeasure P.law (fun n ω =>
      let τ := phaseEulerUniformGrid a b n
      ∑ j ∈ Finset.range n, F n j ω * hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω)
      atTop (fun _ => 0) := by
  let bad (m : ℕ) : Set P.Sample := ⋃ n : ℕ, ⋃ j : Fin n, {ω | (m:ℝ) < |F n j.val ω|}
  have hM (n j : ℕ) : Measurable (F n j) :=
    (hF n j).mono (noisePast_le_space hNoise _) le_rfl
  have hBadMeas (m : ℕ) : MeasurableSet (bad m) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hM n j.val))
  have hBad (m : ℕ) (ω : P.Sample) :
      ω ∈ bad m ↔ ∃ n j : ℕ, j < n ∧ (m:ℝ) < |F n j ω| := by
    simp only [bad,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨n,j,hj⟩
      exact ⟨n,j.val,j.isLt,hj⟩
    · rintro ⟨n,j,hjn,hj⟩
      exact ⟨n, ⟨j,hjn⟩,hj⟩
  have hAnti : Antitone bad := by
    intro m k hmk ω hω
    obtain ⟨n,j,hjn,hjk⟩ := (hBad k ω).mp hω
    exact (hBad m ω).mpr ⟨n,j,hjn,(Nat.cast_le.mpr hmk : (m:ℝ) ≤ k).trans_lt hjk⟩
  have hNull : P.law (⋂ m, bad m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hBound] with ω hω
    obtain ⟨R,hR⟩ := hω
    obtain ⟨m,hm⟩ := exists_nat_ge R
    intro hi
    obtain ⟨n,j,hjn,hj⟩ := (hBad m ω).mp (mem_iInter.mp hi m)
    exact (not_lt_of_ge ((hR n j hjn).trans hm)) hj
  have hTail : Tendsto (fun m => P.law (bad m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P.law) (s := bad)
      (fun m => (hBadMeas m).nullMeasurableSet) hAnti ⟨0,measure_ne_top _ _⟩
    simpa only [Function.comp_def,hNull] using h
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  have hη₂ : 0 < η/2 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨m,hm⟩ := ENNReal.tendsto_atTop_zero.mp hTail (η/2) hη₂
  let C (n j : ℕ) (ω : P.Sample) := max (-(m:ℝ)) (min (m:ℝ) (F n j ω))
  have hC (n j : ℕ) : @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _ (C n j) := by
    let _ : MeasurableSpace P.Sample := noisePast P (phaseEulerUniformGrid a b n j)
    exact measurable_const.max (measurable_const.min (hF n j))
  have hPos : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hCbound (n j : ℕ) (ω : P.Sample) : |C n j ω| ≤ (m:ℝ) := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (neg_nonpos.mpr hPos |>.trans hPos) (min_le_left _ _)⟩
  have hClipped := tendstoInMeasure_hyperbolicWeightedStepError_weighted hNoise hab hJ C hC hPos hCbound
  obtain ⟨N,hN⟩ := ENNReal.tendsto_atTop_zero.mp (tendstoInMeasure_iff_norm.mp hClipped ε hε) (η/2) hη₂
  refine ⟨N,fun n hn => ?_⟩
  let τ := phaseEulerUniformGrid a b n
  let L (ω : P.Sample) := ∑ j ∈ Finset.range n, F n j ω * hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω
  let K (ω : P.Sample) := ∑ j ∈ Finset.range n, C n j ω * hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω
  have hEq (ω : P.Sample) (hω : ω ∉ bad m) : L ω = K ω := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hjm : |F n j ω| ≤ (m:ℝ) :=
      le_of_not_gt fun h => hω ((hBad m ω).mpr ⟨n,j,hjn,h⟩)
    obtain ⟨hLo,hHi⟩ := abs_le.mp hjm
    simp only [C,min_eq_right hHi,max_eq_right hLo]
  have hInc : {ω | ε ≤ ‖L ω - 0‖} ⊆ {ω | ε ≤ ‖K ω - 0‖} ∪ bad m := by
    intro ω hω
    by_cases hb : ω ∈ bad m
    · exact Or.inr hb
    · exact Or.inl (by simpa only [mem_ofPred_eq,← hEq ω hb] using hω)
  change P.law {ω | ε ≤ ‖L ω - 0‖} ≤ η
  calc
    _ ≤ P.law ({ω | ε ≤ ‖K ω - 0‖} ∪ bad m) := measure_mono hInc
    _ ≤ P.law {ω | ε ≤ ‖K ω - 0‖} + P.law (bad m) := measure_union_le _ _
    _ ≤ η/2 + η/2 := add_le_add (hN n hn) (hm m le_rfl)
    _ = η := ENNReal.add_halves η

end SineBetaMom

end
