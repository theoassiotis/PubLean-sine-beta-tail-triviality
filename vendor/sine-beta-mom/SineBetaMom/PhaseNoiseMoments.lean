module

public import SineBetaMom.PhasePullback
public import SineBetaMom.PhaseNormalization
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem noiseIncrement_hasLaw {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    let G := gaussianReal 0 (Real.toNNReal (b-a))
    HasLaw (noiseIncrement P a b) (G.prod G) P.law :=
  ⟨((hNoise.1 b).sub (hNoise.1 a)).aemeasurable, (hNoise.2.2 a b hab).1⟩

/-- Either real coordinate of a Brownian increment in the phase model
has variance equal to the length of the interval. -/
theorem noiseIncrement_coordinate_hasLaw {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    HasLaw (Prod.fst ∘ noiseIncrement P a b) (gaussianReal 0 (Real.toNNReal (b-a))) P.law ∧
      HasLaw (Prod.snd ∘ noiseIncrement P a b) (gaussianReal 0 (Real.toNNReal (b-a))) P.law := by
  let G := gaussianReal 0 (Real.toNNReal (b-a))
  have hInc := noiseIncrement_hasLaw hNoise hab
  have hFst : HasLaw Prod.fst G (G.prod G) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hSnd : HasLaw Prod.snd G (G.prod G) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact ⟨hFst.comp hInc, hSnd.comp hInc⟩

theorem indepFun_noiseIncrement_of_adapted {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) {E : Type*} [MeasurableSpace E] {F : P.Sample → E}
    (hAdapted : @Measurable P.Sample E (noisePast P a) inferInstance F) :
    IndepFun F (noiseIncrement P a b) P.law :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (hNoise.2.2 a b hab).2 hAdapted.comap_le)

/-- An integrable multiplier measurable in the raw past gives a centered
product with either Gaussian coordinate of the next increment. -/
theorem adapted_mul_noiseIncrement {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) {F : P.Sample → ℝ}
    (hAdapted : @Measurable P.Sample ℝ (noisePast P a) inferInstance F) (hF : Integrable F P.law) :
    (Integrable (fun ω => F ω * (noiseIncrement P a b ω).1) P.law ∧
      (∫ ω, F ω * (noiseIncrement P a b ω).1 ∂P.law) = 0) ∧
    (Integrable (fun ω => F ω * (noiseIncrement P a b ω).2) P.law ∧
      (∫ ω, F ω * (noiseIncrement P a b ω).2 ∂P.law) = 0) := by
  have hI := indepFun_noiseIncrement_of_adapted hNoise hab hAdapted
  obtain ⟨hFst, hSnd⟩ := noiseIncrement_coordinate_hasLaw hNoise hab
  have hCoordinate (p : ℝ × ℝ → ℝ) (hp : Measurable p)
      (hLaw : HasLaw (p ∘ noiseIncrement P a b) (gaussianReal 0 (Real.toNNReal (b-a))) P.law) :
      Integrable (fun ω => F ω * p (noiseIncrement P a b ω)) P.law ∧
        (∫ ω, F ω * p (noiseIncrement P a b ω) ∂P.law) = 0 := by
    have hG := hLaw.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
    have hIndep := hI.comp measurable_id hp
    refine ⟨hIndep.integrable_mul hF hG, ?_⟩
    have hProd := hIndep.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable hG.aestronglyMeasurable
    change (∫ ω, F ω * p (noiseIncrement P a b ω) ∂P.law) =
      (∫ ω, F ω ∂P.law) * ∫ ω, (p ∘ noiseIncrement P a b) ω ∂P.law at hProd
    rw [hProd, hLaw.integral_eq, integral_id_gaussianReal, mul_zero]
  exact ⟨hCoordinate Prod.fst measurable_fst hFst, hCoordinate Prod.snd measurable_snd hSnd⟩

/-- Every left sum in the paper's exact Itô contract is integrable and
has expectation zero, including the degenerate interval and empty sum. -/
theorem phaseNoiseSum_integrable_integral_eq_zero {P : PhaseModel} {β δ spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Integrable (phaseNoiseSum P spectral a b n) P.law ∧
      (∫ ω, phaseNoiseSum P spectral a b n ω ∂P.law) = 0 := by
  let t (i : ℕ) := a + (i : ℝ) * ((b - a) / (n : ℝ))
  let c (i : ℕ) (ω : P.Sample) := Real.cos (P.phase spectral (t i) ω) - 1
  let s (i : ℕ) (ω : P.Sample) := Real.sin (P.phase spectral (t i) ω)
  let D (i : ℕ) (ω : P.Sample) := c i ω * (noiseIncrement P (t i) (t (i+1)) ω).1 +
    s i ω * (noiseIncrement P (t i) (t (i+1)) ω).2
  have hEach (i : ℕ) : Integrable (D i) P.law ∧ (∫ ω, D i ω ∂P.law) = 0 := by
    have hOrdered : t i ≤ t (i + 1) := by
      dsimp [t]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ i)) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)))
    have hP := (hSDE spectral).1 (t i)
    have hc : @Measurable _ _ (noisePast P (t i)) _ (c i) :=
      (Real.continuous_cos.measurable.comp hP).sub_const 1
    have hs : @Measurable _ _ (noisePast P (t i)) _ (s i) := Real.continuous_sin.measurable.comp hP
    have hcInt : Integrable (c i) P.law :=
      Integrable.of_bound ((hc.mono (noisePast_le_space hNoise (t i)) le_rfl).aestronglyMeasurable) 2
        (Eventually.of_forall fun ω => by
          change |Real.cos (P.phase spectral (t i) ω) - 1| ≤ 2
          have h := Real.abs_cos_le_one (P.phase spectral (t i) ω)
          exact (abs_sub _ _).trans (by rw [abs_one]; linarith))
    have hsInt : Integrable (s i) P.law :=
      Integrable.of_bound ((hs.mono (noisePast_le_space hNoise (t i)) le_rfl).aestronglyMeasurable) 1
        (Eventually.of_forall fun _ => Real.abs_sin_le_one _)
    have hC := (adapted_mul_noiseIncrement hNoise hOrdered hc hcInt).1
    have hS := (adapted_mul_noiseIncrement hNoise hOrdered hs hsInt).2
    refine ⟨hC.1.add hS.1, ?_⟩
    rw [show D i = _ from rfl, integral_add hC.1 hS.1, hC.2, hS.2, add_zero]
  change Integrable (fun ω => ∑ i ∈ Finset.range n, D i ω) P.law ∧
    (∫ ω, ∑ i ∈ Finset.range n, D i ω ∂P.law) = 0
  refine ⟨integrable_finsetSum _ fun i _ => (hEach i).1, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hEach i).1)]
  simp only [(hEach _).2, Finset.sum_const_zero]

/-- The L² phase equation implies an integrable phase increment whose
mean is the mean of the drift integral. No integrability of the phase at
either endpoint is needed. -/
theorem phaseIncrement_integrable_integral_eq {P : PhaseModel} {β δ spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun ω => P.phase spectral b ω - P.phase spectral a ω) P.law ∧
      (∫ ω, P.phase spectral b ω - P.phase spectral a ω ∂P.law) =
        ∫ ω, (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) ∂P.law := by
  let X (ω : P.Sample) := P.phase spectral b ω - P.phase spectral a ω
  let D (ω : P.Sample) := ∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)
  let B (n : ℕ) := phaseNoiseSum P spectral a b n
  let E (n : ℕ) (ω : P.Sample) := X ω - D ω - B n ω
  have hMeasX : Measurable X := (((hSDE spectral).1 b).mono (noisePast_le_space hNoise b) le_rfl).sub
    (((hSDE spectral).1 a).mono (noisePast_le_space hNoise a) le_rfl)
  have hMeasD : AEMeasurable D P.law := aemeasurable_phaseDrift_integral hNoise hSDE spectral a b
  have hIntD : Integrable D P.law := by
    let f (t : ℝ) := spectral * (β/4) * Real.exp (β*t/4)
    have hF : Continuous f := by unfold f; fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
      (s := Icc a b)
    have hBound (ω : P.Sample) (t : ℝ) (ht : t ∈ Icc a b) :
        ‖phaseDrift β δ spectral t (P.phase spectral t ω)‖ ≤ C + ‖δ‖ := by
      change ‖f t - δ * Real.sin (P.phase spectral t ω)‖ ≤ _
      refine (norm_sub_le ..).trans (add_le_add (hC t ht) ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    apply Integrable.of_bound hMeasD.aestronglyMeasurable
      ((C + ‖δ‖) * (volume (Icc a b)).toReal)
    exact Eventually.of_forall fun ω => norm_setIntegral_le_of_norm_le_const
      isCompact_Icc.measure_lt_top (hBound ω)
  have hMeanB (n : ℕ) := phaseNoiseSum_integrable_integral_eq_zero hNoise hSDE hab n
    (spectral := spectral)
  have hMeasE (n : ℕ) : AEStronglyMeasurable (E n) P.law :=
    (hMeasX.aestronglyMeasurable.sub hMeasD.aestronglyMeasurable).sub (hMeanB n).1.aestronglyMeasurable
  have hResidual : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂P.law) atTop (𝓝 0) :=
    (hSDE spectral).2.2 a b hab
  have hL2 : Tendsto (fun n => eLpNorm (E n) 2 P.law) atTop (𝓝 0) := by
    have hEq (n : ℕ) : eLpNorm (E n) 2 P.law =
        (∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂P.law) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) (hMeasE n), eLpNorm'_eq_lintegral_enorm]
      norm_num only [ENNReal.toReal_ofNat]
      congr 2
      funext ω
      rw [Real.enorm_eq_ofReal_abs]
      have hPow := ENNReal.rpow_natCast (ENNReal.ofReal |E n ω|) 2
      simp only [Nat.cast_ofNat] at hPow
      rw [hPow, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    simp_rw [hEq]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hResidual
  have hIntE : ∀ᶠ n in atTop, Integrable (E n) P.law :=
    (hL2.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1)).mono fun n hn => by
      have hMem : MemLp (E n) 2 P.law := memLp_iff.mpr (hn.trans ENNReal.one_lt_top)
      exact hMem.integrable (by norm_num)
  obtain ⟨n, hn⟩ := hIntE.exists
  have hIntX : Integrable X P.law := by
    have hEq : X = E n + B n + D := by funext ω; dsimp [E]; ring
    rw [hEq]
    exact (hn.add (hMeanB n).1).add hIntD
  refine ⟨hIntX, sub_eq_zero.mp ?_⟩
  have hBound : ∀ᶠ n in atTop, ‖(∫ ω, X ω ∂P.law) - ∫ ω, D ω ∂P.law‖ₑ ≤
      eLpNorm (E n) 2 P.law := by
    filter_upwards [hIntE] with n _
    have hI : (∫ ω, E n ω ∂P.law) = (∫ ω, X ω ∂P.law) - ∫ ω, D ω ∂P.law := by
      have hIntB : Integrable (B n) P.law := (hMeanB n).1
      change (∫ ω, (X - D) ω - B n ω ∂P.law) = _
      rw [integral_sub (hIntX.sub hIntD) hIntB]
      have hMean : (∫ ω, B n ω ∂P.law) = 0 := (hMeanB n).2
      rw [show (∫ ω, (X - D) ω ∂P.law) = _ from integral_sub hIntX hIntD, hMean, sub_zero]
    rw [← hI]
    exact (enorm_integral_le_lintegral_enorm _).trans <|
      (eLpNorm_one_eq_lintegral_enorm (hMeasE n)).ge.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  exact enorm_eq_zero.mp (nonpos_iff_eq_zero.mp (ge_of_tendsto hL2 hBound))

/-- At zero tilt the mean phase increment is exactly the increment of
the deterministic spectral time change. -/
theorem integral_sinePhaseIncrement {P : PhaseModel} {β spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β 0)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ ω, P.phase spectral b ω - P.phase spectral a ω ∂P.law) =
      spectral * (Real.exp (β*b/4) - Real.exp (β*a/4)) := by
  rw [(phaseIncrement_integrable_integral_eq hNoise hSDE hab).2]
  simp only [phaseDrift, zero_mul, sub_zero, integral_phaseSpectralDrift β spectral hab,
    integral_const, probReal_univ, one_smul]

end SineBetaMom

end
