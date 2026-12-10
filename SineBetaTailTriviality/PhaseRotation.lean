module

public import SineBetaMom.PhaseNoiseIsometry
public import SineBetaMom.BrownianAdaptedIntegralSubstitution
public import SineBetaMom.BrownianPredictableRotationLimit
public import SineBetaMom.BrownianUniformMeshConvergence
public import SineBetaMom.BrownianTiltPathLimit
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaMom

noncomputable section

/-- The zero-tilt phase increment after subtracting its exact drift. -/
def sinePhaseCenteredIncrement (P : PhaseModel) (β r a b : ℝ) (ω : P.Sample) : ℝ :=
  P.phase r b ω - P.phase r a ω -
    r * (Real.exp (β*b/4) - Real.exp (β*a/4))

theorem measurable_sinePhaseCenteredIncrement_past {P : PhaseModel} {β r a b : ℝ}
    (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    @Measurable _ _ (noisePast P b) _ (sinePhaseCenteredIncrement P β r a b) := by
  exact (((hS r).1 b).sub (((hS r).1 a).mono (monotone_noisePast P hab) le_rfl)).sub_const _

private theorem real_eLpNorm_two_eq_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hf, eLpNorm'_eq_lintegral_enorm]
  norm_num only [ENNReal.toReal_ofNat]
  congr 2
  funext ω
  rw [Real.enorm_eq_ofReal_abs]
  have hPow := ENNReal.rpow_natCast (ENNReal.ofReal |f ω|) 2
  simp only [Nat.cast_ofNat] at hPow
  rw [hPow, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

private def sinePhaseNoiseCoeff (P : PhaseModel) (r t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  (Real.cos (P.phase r t ω)-1, Real.sin (P.phase r t ω))

private theorem measurable_sinePhaseNoiseCoeff_past {P : PhaseModel} {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) (r t : ℝ) :
    @Measurable _ _ (noisePast P t) _ (sinePhaseNoiseCoeff P r t) := by
  exact ((Real.continuous_cos.measurable.comp ((hS r).1 t)).sub_const 1).prodMk
    (Real.continuous_sin.measurable.comp ((hS r).1 t))

private theorem norm_sinePhaseNoiseCoeff_le (P : PhaseModel) (r t : ℝ) (ω : P.Sample) :
    ‖sinePhaseNoiseCoeff P r t ω‖ ≤ 2 := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, (Real.abs_sin_le_one _).trans (by norm_num)⟩
  change |Real.cos (P.phase r t ω)-1| ≤ 2
  have h := Real.abs_cos_le_one (P.phase r t ω)
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

theorem memLp_sinePhaseNoiseSum {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β r a b : ℝ} (hS : SolvesPhaseSDE P β 0)
    (hab : a ≤ b) (n : ℕ) : MemLp (phaseNoiseSum P r a b n) 2 P.law :=
  brownianAdaptedUniformSum_memLp hN (measurable_sinePhaseNoiseCoeff_past hS r)
    (norm_sinePhaseNoiseCoeff_le P r) hab n

theorem measurable_sinePhaseNoiseSum {P : PhaseModel} (hN : IsBrownianNoise P) {β r a b : ℝ}
    (hS : SolvesPhaseSDE P β 0) (n : ℕ) :
    Measurable (phaseNoiseSum P r a b n) := by
  unfold phaseNoiseSum
  apply Finset.measurable_fun_sum
  intro i _
  have hPhase (t : ℝ) : Measurable (P.phase r t) :=
    ((hS r).1 t).mono (noisePast_le_space hN t) le_rfl
  have hInc (s t : ℝ) : Measurable (noiseIncrement P s t) := (hN.1 t).sub (hN.1 s)
  exact (((Real.continuous_cos.measurable.comp (hPhase _)).sub_const 1).mul
    (hInc _ _).fst).add ((Real.continuous_sin.measurable.comp (hPhase _)).mul (hInc _ _).snd)

theorem tendsto_eLpNorm_sinePhaseNoiseSum {P : PhaseModel} (hN : IsBrownianNoise P)
    {β r a b : ℝ} (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    Tendsto (fun n => eLpNorm (phaseNoiseSum P r a b n -
      sinePhaseCenteredIncrement P β r a b) 2 P.law) atTop (𝓝 0) := by
  have hMeas := (measurable_sinePhaseCenteredIncrement_past (r := r) hS hab).mono
    (noisePast_le_space hN b) le_rfl
  have hResidual := (hS r).2.2 a b hab
  simp only [phaseDrift, zero_mul, sub_zero, integral_phaseSpectralDrift β r hab] at hResidual
  have hSquare (n : ℕ) : eLpNorm (phaseNoiseSum P r a b n -
      sinePhaseCenteredIncrement P β r a b) 2 P.law =
      (∫⁻ ω, ENNReal.ofReal
        ((sinePhaseCenteredIncrement P β r a b ω - phaseNoiseSum P r a b n ω)^2) ∂P.law) ^
        (1/2 : ℝ) := by
    rw [eLpNorm_sub_comm, real_eLpNorm_two_eq_lintegral_sq
      ((hMeas.sub (measurable_sinePhaseNoiseSum hN hS n)).aestronglyMeasurable)]
    rfl
  simp_rw [hSquare]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2 : ℝ)),
    sinePhaseCenteredIncrement] using
    ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hResidual

theorem tendstoInMeasure_sinePhaseNoiseSum {P : PhaseModel} (hN : IsBrownianNoise P)
    {β r a b : ℝ} (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    TendstoInMeasure P.law (phaseNoiseSum P r a b) atTop (sinePhaseCenteredIncrement P β r a b) :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (tendsto_eLpNorm_sinePhaseNoiseSum hN hS hab)

/-- The actual phase residual has a variance bound independent of the spectral parameter. -/
theorem sinePhaseCenteredIncrement_memLp_and_integral_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β r a b : ℝ} (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    MemLp (sinePhaseCenteredIncrement P β r a b) 2 P.law ∧
    (∫ ω, (sinePhaseCenteredIncrement P β r a b ω)^2 ∂P.law) ≤ 4*(b-a) := by
  let X := sinePhaseCenteredIncrement P β r a b
  let B := phaseNoiseSum P r a b
  have hX : Measurable X := (measurable_sinePhaseCenteredIncrement_past hS hab).mono
    (noisePast_le_space hN b) le_rfl
  have hMeas (n : ℕ) : AEStronglyMeasurable (B n) P.law :=
    (measurable_sinePhaseNoiseSum hN hS n).aestronglyMeasurable
  let C := ENNReal.ofReal (4*(b-a)) ^ (1/2 : ℝ)
  have hSmall : eLpNorm X 2 P.law ≤ C := by
    apply eLpNorm_le_of_tendstoInMeasure _
      (tendstoInMeasure_sinePhaseNoiseSum hN hS hab) hMeas
    apply Eventually.of_forall
    intro n
    rw [real_eLpNorm_two_eq_lintegral_sq (hMeas n)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hMem := (memLp_sinePhaseNoiseSum hN hS (r := r) hab n)
    rw [← ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_phaseNoiseSum_sq_le hN hS hab n)
  have hXmem : MemLp X 2 P.law :=
    hSmall.trans_lt (show C < ⊤ by dsimp [C]; finiteness)
  refine ⟨hXmem, ?_⟩
  rw [real_eLpNorm_two_eq_lintegral_sq hX.aestronglyMeasurable] at hSmall
  have hLin : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P.law) ≤ ENNReal.ofReal (4*(b-a)) :=
    (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1/2 : ℝ))).mp hSmall
  rw [← ofReal_integral_eq_lintegral_ofReal hXmem.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hLin

/-- Orthogonal rotation of the driver by minus the anchor phase turns the
difference of the original coefficients into the coefficient of the phase difference. -/
theorem sinePhase_relative_noise_coefficient (p a : ℝ) (z : ℝ × ℝ) :
    (Real.cos p - Real.cos a)*z.1 + (Real.sin p - Real.sin a)*z.2 =
      (Real.cos (p-a)-1)*(brownianPlanarOrthogonal false (Real.cos a) (-Real.sin a) z).1 +
      Real.sin (p-a)*(brownianPlanarOrthogonal false (Real.cos a) (-Real.sin a) z).2 := by
  simp only [brownianPlanarOrthogonal, Bool.false_eq_true, ite_false,
    Real.cos_sub, Real.sin_sub]
  have h := Real.sin_sq_add_cos_sq a
  linear_combination -(Real.cos p * z.1 + Real.sin p * z.2) * h

/-- Rows of the rotation by the negative anchor phase, in real coordinates. -/
def sinePhaseRotationRow (P : PhaseModel) (r : ℝ) (second : Bool)
    (t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  let x := P.phase r t ω
  if second then (-Real.sin x, Real.cos x) else (Real.cos x, Real.sin x)

theorem measurable_sinePhaseRotationRow_past {P : PhaseModel} {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) (r : ℝ) (second : Bool) (t : ℝ) :
    @Measurable _ _ (noisePast P t) _ (sinePhaseRotationRow P r second t) := by
  have hc := Real.continuous_cos.measurable.comp ((hS r).1 t)
  have hs := Real.continuous_sin.measurable.comp ((hS r).1 t)
  cases second
  · exact hc.prodMk hs
  · exact hs.neg.prodMk hc

theorem norm_sinePhaseRotationRow_le (P : PhaseModel) (r : ℝ) (second : Bool)
    (t : ℝ) (ω : P.Sample) : ‖sinePhaseRotationRow P r second t ω‖ ≤ 1 := by
  cases second
  · simpa [sinePhaseRotationRow, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using
      And.intro (Real.abs_cos_le_one (P.phase r t ω)) (Real.abs_sin_le_one (P.phase r t ω))
  · simpa [sinePhaseRotationRow, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using
      And.intro (Real.abs_sin_le_one (P.phase r t ω)) (Real.abs_cos_le_one (P.phase r t ω))

theorem ae_continuous_sinePhaseRotationRow {P : PhaseModel} {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) (r : ℝ) (second : Bool) :
    ∀ᵐ ω ∂P.law, Continuous (fun t => sinePhaseRotationRow P r second t ω) := by
  filter_upwards [(hS r).2.1] with ω hω
  have hc := Real.continuous_cos.comp hω.1
  have hs := Real.continuous_sin.comp hω.1
  cases second
  · exact hc.prodMk hs
  · exact hs.neg.prodMk hc

/-- The checked stochastic integral of an actual rotated driver on a fixed interval. -/
def sinePhaseRotatedCoordinate {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (r : ℝ) (second : Bool) {a b : ℝ} (hab : a ≤ b) : P.Sample → ℝ :=
  brownianAdaptedUniformIntegral hN (measurable_sinePhaseRotationRow_past hS r second)
    (norm_sinePhaseRotationRow_le P r second) hab
    ((ae_continuous_sinePhaseRotationRow hS r second).mono fun _ h => h.continuousOn)

theorem sinePhaseRotatedCoordinate_spec {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (r : ℝ) (second : Bool) {a b : ℝ} (hab : a ≤ b) :
    let I := sinePhaseRotatedCoordinate hN hS r second hab
    @Measurable _ _ (noisePast P b) _ I ∧ MemLp I 2 P.law ∧
      Tendsto (fun n => eLpNorm
        (brownianAdaptedUniformSum P (sinePhaseRotationRow P r second) a b n - I)
          2 P.law) atTop (𝓝 0) :=
  brownianAdaptedUniformIntegral_spec hN (measurable_sinePhaseRotationRow_past hS r second)
    (norm_sinePhaseRotationRow_le P r second) hab
    ((ae_continuous_sinePhaseRotationRow hS r second).mono fun _ h => h.continuousOn)

/-- The pair of Itô integrals defines the increment of the rotated driver. -/
def sinePhaseRotatedIncrement {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (r : ℝ) {a b : ℝ} (hab : a ≤ b) (ω : P.Sample) : ℝ × ℝ :=
  (sinePhaseRotatedCoordinate hN hS r false hab ω,
    sinePhaseRotatedCoordinate hN hS r true hab ω)

theorem measurable_sinePhaseRotatedIncrement_past {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    @Measurable _ _ (noisePast P b) _ (sinePhaseRotatedIncrement hN hS r hab) :=
  (sinePhaseRotatedCoordinate_spec hN hS r false hab).1.prodMk
    (sinePhaseRotatedCoordinate_spec hN hS r true hab).1

def sinePhaseRotatedNoiseSum (P : PhaseModel) (r a b : ℝ)
    (n : ℕ) (ω : P.Sample) : ℝ × ℝ :=
  let t := phaseEulerUniformGrid a b n
  ∑ i ∈ Finset.range n, brownianPlanarOrthogonal false
    (Real.cos (P.phase r (t i) ω)) (-Real.sin (P.phase r (t i) ω))
      (noiseIncrement P (t i) (t (i+1)) ω)

theorem sinePhaseRotatedNoiseSum_eq_coordinates (P : PhaseModel) (r a b : ℝ) (n : ℕ)
    (ω : P.Sample) :
    sinePhaseRotatedNoiseSum P r a b n ω =
      (brownianAdaptedUniformSum P (sinePhaseRotationRow P r false) a b n ω,
        brownianAdaptedUniformSum P (sinePhaseRotationRow P r true) a b n ω) := by
  unfold sinePhaseRotatedNoiseSum brownianAdaptedUniformSum
  dsimp only
  apply Prod.ext
  · simp [Prod.fst_sum, brownianPlanarOrthogonal, sinePhaseRotationRow, sub_eq_add_neg]
  · simp [Prod.snd_sum, brownianPlanarOrthogonal, sinePhaseRotationRow]

theorem tendstoInMeasure_sinePhaseRotatedNoiseSum {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P.law (sinePhaseRotatedNoiseSum P r a b) atTop
      (sinePhaseRotatedIncrement hN hS r hab) := by
  have hEq : sinePhaseRotatedNoiseSum P r a b = fun n ω =>
      (brownianAdaptedUniformSum P (sinePhaseRotationRow P r false) a b n ω,
        brownianAdaptedUniformSum P (sinePhaseRotationRow P r true) a b n ω) :=
    funext fun n => funext (sinePhaseRotatedNoiseSum_eq_coordinates P r a b n)
  rw [hEq]
  exact tendstoInMeasure_prodMk
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (sinePhaseRotatedCoordinate_spec hN hS r false hab).2.2)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (sinePhaseRotatedCoordinate_spec hN hS r true hab).2.2)

/-- The anchor noise is the first rotated coordinate minus the first original one. -/
theorem ae_sinePhaseCenteredIncrement_eq_rotated_sub_original {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β r a b : ℝ} (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    (∀ᵐ ω ∂P.law, sinePhaseCenteredIncrement P β r a b ω =
      (sinePhaseRotatedIncrement hN hS r hab ω).1 - (noiseIncrement P a b ω).1) := by
  have hMeas (n : ℕ) : AEMeasurable
      (brownianAdaptedUniformSum P (sinePhaseRotationRow P r false) a b n) P.law :=
    ((measurable_brownianAdaptedUniformSum_past
      (measurable_sinePhaseRotationRow_past hS r false) hab n).mono
      (noisePast_le_space hN b) le_rfl).aemeasurable
  have hNoise : AEMeasurable (fun ω => (noiseIncrement P a b ω).1) P.law :=
    (((hN.1 b).sub (hN.1 a)).fst).aemeasurable
  have hRot := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (sinePhaseRotatedCoordinate_spec hN hS r false hab).2.2
  have hConst : TendstoInMeasure P.law (fun _ : ℕ => fun ω => (noiseIncrement P a b ω).1)
      atTop (fun ω => (noiseIncrement P a b ω).1) := by
    intro ε hε
    simp [not_le_of_gt hε]
  have hT := tendstoInMeasure_map_continuous_real_pair hMeas
    (fun _ : ℕ => hNoise) hRot hConst (φ := fun p => p.1-p.2) (by fun_prop)
  have hMesh : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P.law,
      brownianAdaptedUniformSum P (sinePhaseRotationRow P r false) a b n ω -
        (noiseIncrement P a b ω).1 = phaseNoiseSum P r a b n ω := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Eventually.of_forall
    intro ω
    let t := phaseEulerUniformGrid a b n
    have hTel : (∑ i ∈ Finset.range n, (noiseIncrement P (t i) (t (i+1)) ω).1) =
        (noiseIncrement P a b ω).1 := by
      simp only [noiseIncrement, Prod.fst_sub]
      calc
        _ = (P.noise (t n) ω).1 - (P.noise (t 0) ω).1 :=
          Finset.sum_range_sub (fun j => (P.noise (t j) ω).1) n
        _ = _ := by rw [show t n=b from phaseEulerUniformGrid_last a b hn,
          show t 0=a from phaseEulerUniformGrid_zero a b n]
    rw [← hTel]
    unfold brownianAdaptedUniformSum phaseNoiseSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sinePhaseRotationRow, t, phaseEulerUniformGrid, Bool.false_eq_true, ite_false]
    ring
  have hR := hT.congr' hMesh EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_sinePhaseNoiseSum hN hS hab) hR


end

end SineBetaTailTriviality

end
