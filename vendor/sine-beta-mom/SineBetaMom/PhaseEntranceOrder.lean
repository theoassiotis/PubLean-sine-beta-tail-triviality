module

public import SineBetaMom.PhaseEntranceGrid
public import SineBetaMom.PhaseEntranceDissipation
public import SineBetaMom.PhaseFiniteUniqueness
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- At every deterministic time, the equality event is an absorbing event
for the two solutions with the same driver. Separate phase moments are
unnecessary. -/
theorem ae_phaseDifference_eq_zero_on_start_eq_zero {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∀ᵐ ω ∂P.law, phaseDifference P phase spectral a ω = 0 →
      phaseDifference P phase spectral b ω = 0 := by
  let A := {ω | phaseDifference P phase spectral a ω = 0}
  have hA : @MeasurableSet _ (noisePast P a) A :=
    measurableSet_eq_fun (measurable_phaseDifference hP hQ) measurable_const
  have hAm : MeasurableSet A := noisePast_le_space hNoise a _ hA
  have hStart : ∀ᵐ ω ∂P.law.restrict A, |phaseDifference P phase spectral a ω| ≤ 0 := by
    filter_upwards [ae_restrict_mem hAm] with ω hω
    change phaseDifference P phase spectral a ω = 0 at hω
    simp [hω]
  obtain ⟨hMem, hInt⟩ := phaseDifference_setIntegral_sq_le_of_bounded_start hNoise hab
    (le_rfl (a := b-a)) hP hQ hA hStart
  have hZero : (∫ ω in A, phaseDifference P phase spectral b ω ^ 2 ∂P.law) = 0 :=
    le_antisymm (hInt.trans (by simp)) (integral_nonneg fun _ => sq_nonneg _)
  have hEq := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (phaseDifference P phase spectral b ω))
    hMem.integrable_sq).mp hZero
  exact (ae_restrict_iff' hAm).mp <| hEq.mono fun ω hω =>
    (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hω

private theorem measure_phaseDifference_tail_after_small {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b T ε r : ℝ}
    (hab : a ≤ b) (hLength : b-a ≤ T) (hr : 0 < r)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hSmall : A ⊆ {ω | |phaseDifference P phase spectral a ω| ≤ ε}) :
    P.law (A ∩ {ω | r ≤ |phaseDifference P phase spectral b ω|}) ≤
      ENNReal.ofReal (phaseStabilityConstant δ T * ε^2 / r^2) * P.law A := by
  let d := phaseDifference P phase spectral b
  let C := phaseStabilityConstant δ T
  have hC : 0 ≤ C := (zero_le_one' ℝ).trans (one_le_phaseStabilityConstant δ T)
  have hAm : MeasurableSet A := noisePast_le_space hNoise a _ hA
  have hd : Measurable d := (measurable_phaseDifference hP hQ).mono (noisePast_le_space hNoise b) le_rfl
  have hStart : ∀ᵐ ω ∂P.law.restrict A, |phaseDifference P phase spectral a ω| ≤ ε :=
    (ae_restrict_mem hAm).mono hSmall
  obtain ⟨hMem, hInt⟩ := phaseDifference_setIntegral_sq_le_of_bounded_start hNoise hab
    hLength hP hQ hA hStart
  have hr' : 0 < r ^ 2 := by positivity
  let B := {ω | r ≤ |d ω|}
  have hBm : MeasurableSet B := measurableSet_le measurable_const (continuous_abs.measurable.comp hd)
  have hSub : B ⊆ {ω | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal (d ω^2)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    have h : r ≤ |d ω| := hω
    rw [← sq_abs (d ω)]
    exact pow_le_pow_left₀ hr.le h _
  have hMark := meas_ge_le_lintegral_div (μ := P.law.restrict A)
    ((hd.pow_const 2).ennreal_ofReal.aemeasurable) (ε := ENNReal.ofReal (r^2))
    (ENNReal.ofReal_pos.mpr hr').ne' ENNReal.ofReal_ne_top
  have hLin := ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg (d ω))
  have hCa : ENNReal.ofReal (C * (P.law.real A * ε^2)) =
      ENNReal.ofReal (C * ε^2) * P.law A := by
    rw [show C * (P.law.real A * ε^2) = (C * ε^2) * P.law.real A by ring,
      ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _)), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change P.law (A ∩ B) ≤ _
  have hRestr : P.law (A ∩ B) = (P.law.restrict A) B := by rw [Measure.restrict_apply hBm, inter_comm]
  rw [hRestr]
  calc
    _ ≤ (∫⁻ ω in A, ENNReal.ofReal (d ω^2) ∂P.law) / ENNReal.ofReal (r^2) :=
      (measure_mono hSub).trans hMark
    _ ≤ ENNReal.ofReal (C * (P.law.real A * ε^2)) / ENNReal.ofReal (r^2) := by
      rw [← hLin]
      gcongr
    _ = ENNReal.ofReal (C * ε^2 / r^2) * P.law A := by
      rw [hCa, ENNReal.ofReal_div_of_pos hr', div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

/-- The sign of a same-driver phase difference cannot change on a finite
interval. The proof uses the adapted near-zero first-hit estimate. -/
theorem ae_phaseDifference_mul_nonneg {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∀ᵐ ω ∂P.law, 0 ≤ phaseDifference P phase spectral a ω * phaseDifference P phase spectral b ω := by
  refine ae_phaseDifference_mul_nonneg_of_stability (monotone_noisePast P) (noisePast_le_space hNoise)
    (fun t => measurable_phaseDifference (t := t) hP hQ) ?_ hab
    (C := phaseStabilityConstant δ (b-a)) ?_
  · filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω hPω hQω
    exact hPω.1.sub hQω.1
  · intro t ht ε r _ hr A hA hSmall
    exact measure_phaseDifference_tail_after_small hNoise ht.2.le (by linarith [ht.1])
      hr hP hQ hA hSmall

/-- A sign fixed by the initial value, including the choice +1 at zero. -/
noncomputable def phaseInitialSign (P : PhaseModel)
    (phase : ℝ → ℝ → P.Sample → ℝ) (spectral a : ℝ) (ω : P.Sample) : ℝ :=
  if phaseDifference P phase spectral a ω < 0 then -1 else 1

theorem phaseInitialSign_eq_one_or_neg_one (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral a : ℝ) (ω : P.Sample) :
    phaseInitialSign P phase spectral a ω = 1 ∨ phaseInitialSign P phase spectral a ω = -1 := by
  unfold phaseInitialSign
  split <;> simp

theorem measurable_phaseInitialSign {P : PhaseModel} {β δ spectral a : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    @Measurable _ _ (noisePast P a) _ (phaseInitialSign P phase spectral a) := by
  classical
  exact measurable_const.piecewise (measurableSet_lt (measurable_phaseDifference hP hQ)
    measurable_const) measurable_const

theorem ae_phaseInitialSign_mul_difference_eq_abs {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∀ᵐ ω ∂P.law, phaseInitialSign P phase spectral a ω * phaseDifference P phase spectral b ω =
      |phaseDifference P phase spectral b ω| := by
  filter_upwards [ae_phaseDifference_mul_nonneg (spectral := spectral) hNoise hab hP hQ,
    ae_phaseDifference_eq_zero_on_start_eq_zero (spectral := spectral) hNoise hab hP hQ] with ω hProd hZero
  by_cases h : phaseDifference P phase spectral a ω < 0
  · have hn : phaseDifference P phase spectral b ω ≤ 0 := nonpos_of_mul_nonneg_right hProd h
    simp [phaseInitialSign, h, abs_of_nonpos hn]
  · have hn : 0 ≤ phaseDifference P phase spectral b ω := by
      rcases (le_of_not_gt h).eq_or_lt with hz | hp
      · simp [hZero hz.symm]
      · exact nonneg_of_mul_nonneg_right hProd hp
    simp [phaseInitialSign, h, abs_of_nonneg hn]

end SineBetaMom

end
