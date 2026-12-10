module

public import SineBetaTailTriviality.PhaseRotation
public import SineBetaMom.BrownianAdaptedIntegralBoundedMul
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SineBetaTailTriviality

open SineBetaMom

noncomputable section

def sinePhaseRelative (P : PhaseModel) (r y t : ℝ) (ω : P.Sample) : ℝ :=
  P.phase (r+y) t ω - P.phase r t ω

theorem measurable_sinePhaseRelative_past {P : PhaseModel} {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) (r y t : ℝ) :
    @Measurable _ _ (noisePast P t) _ (sinePhaseRelative P r y t) :=
  ((hS (r+y)).1 t).sub ((hS r).1 t)

private theorem clock_increment_le {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) (hb : b ≤ 0) :
    Real.exp (β*b/4)-Real.exp (β*a/4) ≤ β/4 * (b-a) := by
  rw [← one_mul (Real.exp (β*b/4)-Real.exp (β*a/4)), ← integral_phaseSpectralDrift β 1 hab]
  calc
    (∫ t in Icc a b, 1 * (β/4) * Real.exp (β*t/4)) ≤ ∫ _ : ℝ in Icc a b, β/4 := by
      apply setIntegral_mono_on ((by fun_prop : Continuous (fun t : ℝ =>
        1 * (β/4) * Real.exp (β*t/4))).continuousOn.integrableOn_Icc)
        ((continuous_const : Continuous (fun _ : ℝ => β/4)).continuousOn.integrableOn_Icc)
        measurableSet_Icc
      intro t ht
      rw [one_mul]
      apply mul_le_of_le_one_right (by positivity)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hβ.le (ht.2.trans hb)) (by norm_num))
    _ = _ := by simp [hab, mul_comm]

/-- On a fixed nonpositive time window, relative phases have a uniform
short-time second-moment bound independent of the anchor. -/
theorem sinePhaseRelative_increment_memLp_and_integral_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β r y a b : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    (hab : a ≤ b) (hb : b ≤ 0) (hShort : b-a ≤ 1) :
    MemLp (sinePhaseRelative P r y b - sinePhaseRelative P r y a) 2 P.law ∧
    (∫ ω, (sinePhaseRelative P r y b ω - sinePhaseRelative P r y a ω)^2 ∂P.law)
      ≤ (32 + 2*(|y| *(β/4))^2)*(b-a) := by
  let X := sinePhaseCenteredIncrement P β (r+y) a b
  let Y := sinePhaseCenteredIncrement P β r a b
  let C := (|y| *(β/4))^2
  let K := y*(Real.exp (β*b/4)-Real.exp (β*a/4))
  have hEq : (fun ω => sinePhaseRelative P r y b ω - sinePhaseRelative P r y a ω) =
      X - Y + fun _ => K := by
    funext ω
    simp only [X, Y, K, sinePhaseCenteredIncrement, sinePhaseRelative, Pi.add_apply, Pi.sub_apply]
    ring
  obtain ⟨hX, hXsq⟩ :=
    sinePhaseCenteredIncrement_memLp_and_integral_sq_le (r := r+y) hN hS hab
  obtain ⟨hY, hYsq⟩ :=
    sinePhaseCenteredIncrement_memLp_and_integral_sq_le (r := r) hN hS hab
  have hMem : MemLp (X - Y + fun _ : P.Sample => K) 2 P.law :=
    (hX.sub hY).add (memLp_const K)
  have hClock0 : 0 ≤ Real.exp (β*b/4)-Real.exp (β*a/4) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by gcongr))
  have hK : K^2 ≤ C * (b-a) := by
    have hAbs : |K| ≤ |y| *(β/4)*(b-a) := by
      rw [show K = _ from rfl, abs_mul, abs_of_nonneg hClock0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (clock_increment_le hβ hab hb) (abs_nonneg _)
    calc
      _ = |K|^2 := (sq_abs K).symm
      _ ≤ (|y| *(β/4)*(b-a))^2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = C * (b-a)^2 := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hShort)]) (sq_nonneg _)
  change MemLp (fun ω => sinePhaseRelative P r y b ω - sinePhaseRelative P r y a ω) 2 P.law ∧ _
  rw [hEq]
  refine ⟨hMem, ?_⟩
  change (∫ ω, ((fun ω => sinePhaseRelative P r y b ω - sinePhaseRelative P r y a ω) ω)^2
    ∂P.law) ≤ _
  rw [hEq]
  have hXX := hX.integrable_sq.const_mul 4
  have hYY := hY.integrable_sq.const_mul 4
  have hZZ : Integrable (fun _ : P.Sample => 2*K^2) P.law := integrable_const _
  calc
    _ ≤ ∫ ω, (4*(X ω)^2 + 4*(Y ω)^2) + 2*K^2 ∂P.law := by
      apply integral_mono hMem.integrable_sq ((hXX.add hYY).add hZZ)
      intro ω
      simp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (X ω + Y ω), sq_nonneg (X ω - Y ω - K)]
    _ = (4*(∫ ω, (X ω)^2 ∂P.law) + 4*(∫ ω, (Y ω)^2 ∂P.law)) + 2*K^2 := by
      have hXX' : Integrable (fun ω => 4*(X ω)^2) P.law := hXX
      have hYY' : Integrable (fun ω => 4*(Y ω)^2) P.law := hYY
      have hSum : Integrable (fun ω => 4*(X ω)^2 + 4*(Y ω)^2) P.law := hXX'.add hYY'
      rw [integral_add hSum hZZ, integral_add hXX' hYY']
      simp [integral_const_mul]
    _ ≤ _ := by dsimp [C] at hK; linarith

/-- The drift-free step error after freezing the relative phase at an
arbitrary starting value known at the left endpoint. -/
def sinePhaseRelativeFrozenError {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (r y : ℝ) {a b : ℝ} (hab : a ≤ b) (U : P.Sample → ℝ) (ω : P.Sample) : ℝ :=
  sinePhaseCenteredIncrement P β (r+y) a b ω - sinePhaseCenteredIncrement P β r a b ω -
    ((Real.cos (U ω)-1) * (sinePhaseRotatedIncrement hN hS r hab ω).1 +
      Real.sin (U ω) * (sinePhaseRotatedIncrement hN hS r hab ω).2)

private def relativeFrozenCoefficient (P : PhaseModel) (r y : ℝ) (U : P.Sample → ℝ)
    (t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  let dC := Real.cos (sinePhaseRelative P r y t ω) - Real.cos (U ω)
  let dS := Real.sin (sinePhaseRelative P r y t ω) - Real.sin (U ω)
  let c := Real.cos (P.phase r t ω)
  let s := Real.sin (P.phase r t ω)
  (dC*c - dS*s, dC*s + dS*c)

private theorem measurable_relativeFrozenCoefficient_past {P : PhaseModel} {β r y a t : ℝ}
    (hS : SolvesPhaseSDE P β 0) {U : P.Sample → ℝ}
    (hU : @Measurable _ _ (noisePast P a) _ U) (hat : a ≤ t) :
    @Measurable _ _ (noisePast P t) _ (relativeFrozenCoefficient P r y U t) := by
  have hUt := hU.mono (monotone_noisePast P hat) le_rfl
  have hX := measurable_sinePhaseRelative_past hS r y t
  have h₁ := (Real.continuous_cos.measurable.comp hX).sub (Real.continuous_cos.measurable.comp hUt)
  have h₂ := (Real.continuous_sin.measurable.comp hX).sub (Real.continuous_sin.measurable.comp hUt)
  have hC := Real.continuous_cos.measurable.comp ((hS r).1 t)
  have hS' := Real.continuous_sin.measurable.comp ((hS r).1 t)
  exact ((h₁.mul hC).sub (h₂.mul hS')).prodMk ((h₁.mul hS').add (h₂.mul hC))

private theorem relativeFrozenCoefficient_norm_le (P : PhaseModel) (r y : ℝ)
    (U : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) :
    ‖relativeFrozenCoefficient P r y U t ω‖ ≤ 4 := by
  have hA : |Real.cos (sinePhaseRelative P r y t ω) - Real.cos (U ω)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans
      (by norm_num))
  have hB : |Real.sin (sinePhaseRelative P r y t ω) - Real.sin (U ω)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans
      (by norm_num))
  have hMul {x z : ℝ} (hx : |x| ≤ 2) (hz : |z| ≤ 1) : |x*z| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hx
  rw [Prod.norm_def, max_le_iff]
  constructor
  · simp only [Real.norm_eq_abs, relativeFrozenCoefficient]
    exact (abs_sub _ _).trans ((add_le_add (hMul hA (Real.abs_cos_le_one _))
      (hMul hB (Real.abs_sin_le_one _))).trans (by norm_num))
  · simp only [Real.norm_eq_abs, relativeFrozenCoefficient]
    exact (abs_add_le _ _).trans ((add_le_add (hMul hA (Real.abs_sin_le_one _))
      (hMul hB (Real.abs_cos_le_one _))).trans (by norm_num))

private theorem relativeFrozenCoefficient_sq_le (P : PhaseModel) (r y : ℝ)
    (U : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) :
    (relativeFrozenCoefficient P r y U t ω).1^2 + (relativeFrozenCoefficient P r y U t ω).2^2
      ≤ 2 * (sinePhaseRelative P r y t ω - U ω)^2 := by
  let x := sinePhaseRelative P r y t ω
  let u := U ω
  let a := P.phase r t ω
  let dC := Real.cos x - Real.cos u
  let dS := Real.sin x - Real.sin u
  have hC : dC^2 ≤ (x-u)^2 := (sq_le_sq).mpr (Real.abs_cos_sub_cos_le x u)
  have hS : dS^2 ≤ (x-u)^2 := (sq_le_sq).mpr (Real.abs_sin_sub_sin_le x u)
  change (dC*Real.cos a-dS*Real.sin a)^2+(dC*Real.sin a+dS*Real.cos a)^2 ≤ _
  calc
    _ = (dC^2+dS^2)*(Real.sin a^2+Real.cos a^2) := by ring
    _ = dC^2+dS^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    _ ≤ _ := by change dC^2 + dS^2 ≤ 2*(x-u)^2; linarith

private theorem tendsto_eLpNorm_sub_of_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {A B : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hXT : Tendsto (fun n => eLpNorm (X n-A) 2 μ) atTop (𝓝 0))
    (hYT : Tendsto (fun n => eLpNorm (Y n-B) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((X n-Y n)-(A-B)) 2 μ) atTop (𝓝 0) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => X n-Y n)
    (fun n => (hX n).sub (hY n)) (A-B) (hA.sub hB)).mp
  have h := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX A hA).mpr hXT).sub
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY B hB).mpr hYT)
  convert h using 1
  · funext n
    exact (hX n).toLp_sub (hY n)
  · rw [hA.toLp_sub hB]

private theorem tendsto_eLpNorm_add_of_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {A B : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hXT : Tendsto (fun n => eLpNorm (X n-A) 2 μ) atTop (𝓝 0))
    (hYT : Tendsto (fun n => eLpNorm (Y n-B) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((X n+Y n)-(A+B)) 2 μ) atTop (𝓝 0) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => X n+Y n)
    (fun n => (hX n).add (hY n)) (A+B) (hA.add hB)).mp
  have h := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX A hA).mpr hXT).add
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY B hB).mpr hYT)
  convert h using 1
  · funext n
    exact (hX n).toLp_add (hY n)
  · rw [hA.toLp_add hB]

private theorem tendsto_relativeFrozenError_mesh {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β r y a b : ℝ} (hS : SolvesPhaseSDE P β 0)
    (hab : a ≤ b) {U : P.Sample → ℝ}
    (hU : @Measurable _ _ (noisePast P a) _ U) :
    MemLp (sinePhaseRelativeFrozenError hN hS r y hab U) 2 P.law ∧
    Tendsto (fun n => eLpNorm
      (brownianAdaptedUniformSum P (relativeFrozenCoefficient P r y U) a b n -
        sinePhaseRelativeFrozenError hN hS r y hab U) 2 P.law) atTop (𝓝 0) := by
  let A := sinePhaseCenteredIncrement P β (r+y) a b
  let B := sinePhaseCenteredIncrement P β r a b
  let R (e : Bool) := sinePhaseRotatedCoordinate hN hS r e hab
  let J (e : Bool) := brownianAdaptedUniformSum P (sinePhaseRotationRow P r e) a b
  let C (ω : P.Sample) := Real.cos (U ω)-1
  let S (ω : P.Sample) := Real.sin (U ω)
  have hA := (sinePhaseCenteredIncrement_memLp_and_integral_sq_le (r := r+y) hN hS hab).1
  have hB := (sinePhaseCenteredIncrement_memLp_and_integral_sq_le (r := r) hN hS hab).1
  have hR (e : Bool) : MemLp (R e) 2 P.law :=
    (sinePhaseRotatedCoordinate_spec hN hS r e hab).2.1
  have hJ (e : Bool) (n : ℕ) : MemLp (J e n) 2 P.law :=
    brownianAdaptedUniformSum_memLp hN (measurable_sinePhaseRotationRow_past hS r e)
      (norm_sinePhaseRotationRow_le P r e) hab n
  have hUg := hU.mono (noisePast_le_space hN a) le_rfl
  have hC : Measurable C := (Real.continuous_cos.measurable.comp hUg).sub_const 1
  have hSg : Measurable S := Real.continuous_sin.measurable.comp hUg
  have hCb (ω : P.Sample) : |C ω| ≤ 2 := (abs_sub _ _).trans (by
    rw [abs_one]; linarith [Real.abs_cos_le_one (U ω)])
  have hSb (ω : P.Sample) : |S ω| ≤ 1 := Real.abs_sin_le_one _
  have hT₁ := tendsto_eLpNorm_sub_of_two
    (memLp_sinePhaseNoiseSum hN hS (r := r+y) hab) (memLp_sinePhaseNoiseSum hN hS (r := r) hab)
    hA hB (tendsto_eLpNorm_sinePhaseNoiseSum hN hS hab) (tendsto_eLpNorm_sinePhaseNoiseSum hN hS hab)
  have hCmem (f : P.Sample → ℝ) (hf : MemLp f 2 P.law) : MemLp (C*f) 2 P.law :=
    brownianAdaptedIntegral_bounded_mul_memLp hC hCb hf
  have hSmem (f : P.Sample → ℝ) (hf : MemLp f 2 P.law) : MemLp (S*f) 2 P.law :=
    brownianAdaptedIntegral_bounded_mul_memLp hSg hSb hf
  have hT₂ := tendsto_eLpNorm_add_of_two (fun n => hCmem _ (hJ false n)) (fun n => hSmem _ (hJ true n))
    (hCmem _ (hR false)) (hSmem _ (hR true))
    (tendsto_eLpNorm_brownianAdaptedIntegral_bounded_mul hC hCb (hJ false) (hR false)
      (sinePhaseRotatedCoordinate_spec hN hS r false hab).2.2)
    (tendsto_eLpNorm_brownianAdaptedIntegral_bounded_mul hSg hSb (hJ true) (hR true)
      (sinePhaseRotatedCoordinate_spec hN hS r true hab).2.2)
  have hT := tendsto_eLpNorm_sub_of_two
    (fun n => (memLp_sinePhaseNoiseSum hN hS (r := r+y) hab n).sub
      (memLp_sinePhaseNoiseSum hN hS (r := r) hab n))
    (fun n => (hCmem _ (hJ false n)).add (hSmem _ (hJ true n)))
    (hA.sub hB) ((hCmem _ (hR false)).add (hSmem _ (hR true))) hT₁ hT₂
  refine ⟨(hA.sub hB).sub ((hCmem _ (hR false)).add (hSmem _ (hR true))), ?_⟩
  convert hT using 1
  funext n
  congr 1
  funext ω
  simp only [Pi.sub_apply]
  congr 1
  change _ = phaseNoiseSum P (r+y) a b n ω - phaseNoiseSum P r a b n ω -
    ((C*J false n) + (S*J true n)) ω
  unfold phaseNoiseSum brownianAdaptedUniformSum
  simp only [J, Pi.add_apply, Pi.mul_apply, brownianAdaptedUniformSum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let t := phaseEulerUniformGrid a b n i
  let z := noiseIncrement P t (phaseEulerUniformGrid a b n (i+1)) ω
  have hRot := sinePhase_relative_noise_coefficient (P.phase (r+y) t ω) (P.phase r t ω) z
  change (relativeFrozenCoefficient P r y U t ω).1 * z.1 +
    (relativeFrozenCoefficient P r y U t ω).2 * z.2 = _
  simp only [relativeFrozenCoefficient, sinePhaseRelative, sinePhaseRotationRow,
    Bool.false_eq_true, ite_false, ite_true, C, S]
  change _ = ((Real.cos (P.phase (r+y) t ω)-1)*z.1 + Real.sin (P.phase (r+y) t ω)*z.2) -
    ((Real.cos (P.phase r t ω)-1)*z.1 + Real.sin (P.phase r t ω)*z.2) -
    (C ω*(Real.cos (P.phase r t ω)*z.1+Real.sin (P.phase r t ω)*z.2) +
      S ω*(-Real.sin (P.phase r t ω)*z.1+Real.cos (P.phase r t ω)*z.2))
  simp only [brownianPlanarOrthogonal, Bool.false_eq_true, ite_false] at hRot
  dsimp [C, S]
  linear_combination -hRot


private theorem integral_mul_eq_real_L2_inner {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W V : Ω → ℝ} (hW : MemLp W 2 μ) (hV : MemLp V 2 μ) :
    (∫ ω, W ω * V ω ∂μ) = ⟪hW.toLp W, hV.toLp V⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp, hV.coeFn_toLp] with ω hw hv
  rw [hw, hv]
  change W ω * V ω = V ω * W ω
  exact mul_comm _ _

/-- On each short mesh cell the actual relative phase, frozen at a past
value U, has a centered noise error bounded in terms of the old squared
error and the squared cell width. Every estimate is uniform in the anchor. -/
theorem sinePhaseRelativeFrozenError_control {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β r y a b : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    (hab : a ≤ b) (hb : b ≤ 0) (hShort : b-a ≤ 1) {U : P.Sample → ℝ}
    (hU : @Measurable _ _ (noisePast P a) _ U)
    (hUerr : MemLp (sinePhaseRelative P r y a - U) 2 P.law) :
    let R := sinePhaseRelativeFrozenError hN hS r y hab U
    let C := 32 + 2*(|y| * (β/4))^2
    MemLp R 2 P.law ∧
    (∫ ω, (R ω)^2 ∂P.law) ≤
      4 * (b-a) * (∫ ω, (sinePhaseRelative P r y a ω - U ω)^2 ∂P.law) +
      4 * C * (b-a)^2 ∧
    ∀ W : P.Sample → ℝ, @Measurable _ _ (noisePast P a) _ W → MemLp W 2 P.law →
      (∫ ω, W ω * R ω ∂P.law) = 0 := by
  intro R C
  let Y (n : ℕ) := brownianAdaptedUniformSum P (relativeFrozenCoefficient P r y U) a b n
  let τ := phaseEulerUniformGrid a b
  let F (n i : ℕ) (ω : P.Sample) := (relativeFrozenCoefficient P r y U (τ n i) ω).1
  let G (n i : ℕ) (ω : P.Sample) := (relativeFrozenCoefficient P r y U (τ n i) ω).2
  let E := sinePhaseRelative P r y a - U
  have hτ (n : ℕ) : Monotone (τ n) := monotone_phaseEulerUniformGrid hab n
  have hLower (n i : ℕ) : a ≤ τ n i := by
    simpa [τ] using hτ n (Nat.zero_le i)
  have hPast (n i : ℕ) : @Measurable _ _ (noisePast P (τ n i)) _
      (relativeFrozenCoefficient P r y U (τ n i)) :=
    measurable_relativeFrozenCoefficient_past hS hU (hLower n i)
  have hF (n i : ℕ) : @Measurable _ _ (noisePast P (τ n i)) _ (F n i) := (hPast n i).fst
  have hG (n i : ℕ) : @Measurable _ _ (noisePast P (τ n i)) _ (G n i) := (hPast n i).snd
  have hMem (n i : ℕ) : MemLp (relativeFrozenCoefficient P r y U (τ n i)) 2 P.law :=
    MemLp.of_bound (((hPast n i).mono (noisePast_le_space hN (τ n i)) le_rfl).aestronglyMeasurable) 4
      (ae_of_all _ (relativeFrozenCoefficient_norm_le P r y U (τ n i)))
  have hFM (n i : ℕ) : MemLp (F n i) 2 P.law := (hMem n i).fst
  have hGM (n i : ℕ) : MemLp (G n i) 2 P.law := (hMem n i).snd
  have hY (n : ℕ) : MemLp (Y n) 2 P.law := by
    unfold Y brownianAdaptedUniformSum
    exact memLp_finsetSum _ fun i _ =>
      (adapted_noiseIncrement_sq hN (hτ n (Nat.le_succ i)) (hF n i) (hG n i)
        (hFM n i) (hGM n i)).1
  obtain ⟨hR, hLimit⟩ := tendsto_relativeFrozenError_mesh (r := r) (y := y) hN hS hab hU
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY R hR).mpr hLimit
  refine ⟨hR, ?_, ?_⟩
  · have hYSq n : (∫ ω, (Y n ω)^2 ∂P.law) ≤
        4*(b-a)*(∫ ω, (E ω)^2 ∂P.law) + 4*C*(b-a)^2 := by
      have hC0 : 0 ≤ C := by dsimp [C]; positivity
      have hE0 : 0 ≤ ∫ ω, (E ω)^2 ∂P.law := integral_nonneg (fun _ => sq_nonneg _)
      have hEach (i : ℕ) (hi : i ∈ Finset.range n) :
          (∫ ω, (F n i ω)^2+(G n i ω)^2 ∂P.law) ≤
            4*(∫ ω, (E ω)^2 ∂P.law)+4*C*(b-a) := by
        have hiN := Finset.mem_range.mp hi
        have hI := phaseEulerUniformGrid_mem_Icc hab ((Nat.zero_le i).trans_lt hiN) hiN.le
        have hIt : τ n i ≤ b := hI.2
        let D := sinePhaseRelative P r y (τ n i) - sinePhaseRelative P r y a
        obtain ⟨hD, hDsq⟩ := sinePhaseRelative_increment_memLp_and_integral_sq_le (r := r) (y := y)
          hN hβ hS (hLower n i) (hIt.trans hb) ((sub_le_sub_right hIt a).trans hShort)
        have hDF : (∫ ω, (D ω)^2 ∂P.law) ≤ C*(b-a) :=
          hDsq.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hIt a) hC0)
        have hD4 := hD.integrable_sq.const_mul 4
        have hE4 := hUerr.integrable_sq.const_mul 4
        have hProof : (∫ ω, (F n i ω)^2+(G n i ω)^2 ∂P.law) ≤
            ∫ ω, 4*(D ω)^2 + 4*(E ω)^2 ∂P.law := by
          apply integral_mono ((hFM n i).integrable_sq.add (hGM n i).integrable_sq)
            (hD4.add hE4)
          intro ω
          refine (relativeFrozenCoefficient_sq_le P r y U (τ n i) ω).trans ?_
          change 2*(sinePhaseRelative P r y (τ n i) ω - U ω)^2 ≤ 4*(D ω)^2 + 4*(E ω)^2
          have hEq : sinePhaseRelative P r y (τ n i) ω - U ω = D ω + E ω := by
            simp only [D, E, Pi.sub_apply]
            ring
          rw [hEq]
          nlinarith [sq_nonneg (D ω-E ω)]
        refine hProof.trans ?_
        have hSplit : (∫ ω, 4*(D ω)^2 + 4*(E ω)^2 ∂P.law) =
            4*(∫ ω, (D ω)^2 ∂P.law)+4*(∫ ω, (E ω)^2 ∂P.law) := by
          rw [integral_add hD4 hE4, integral_const_mul, integral_const_mul]
        rw [hSplit]
        nlinarith [hDF]
      rw [show (∫ ω, (Y n ω)^2 ∂P.law) = ∑ i ∈ Finset.range n,
        (τ n (i+1)-τ n i)*(∫ ω, (F n i ω)^2+(G n i ω)^2 ∂P.law) from
        integral_adaptedNoiseSum_sq hN (τ n) (hτ n) n (F n) (G n) (hF n) (hG n) (hFM n) (hGM n)]
      calc
        _ ≤ ∑ i ∈ Finset.range n, (τ n (i+1)-τ n i) *
          (4*(∫ ω, (E ω)^2 ∂P.law)+4*C*(b-a)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hEach i hi)
              (sub_nonneg.mpr (hτ n (Nat.le_succ i)))
        _ = (τ n n - τ n 0) * (4*(∫ ω, (E ω)^2 ∂P.law)+4*C*(b-a)) := by
          rw [← Finset.sum_mul, Finset.sum_range_sub (τ n) n]
        _ ≤ _ := by
          have h0 : τ n 0 = a := phaseEulerUniformGrid_zero a b n
          have hLast : τ n n ≤ b := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [h0]; exact hab
            · exact (phaseEulerUniformGrid_last a b hn).le
          rw [h0]
          calc
            _ ≤ (b-a) * (4*(∫ ω, (E ω)^2 ∂P.law)+4*C*(b-a)) :=
              mul_le_mul_of_nonneg_right (sub_le_sub_right hLast a) (by positivity)
            _ = _ := by ring
    have hSqLim : Tendsto (fun n => ∫ ω, (Y n ω)^2 ∂P.law) atTop
        (𝓝 (∫ ω, (R ω)^2 ∂P.law)) := by
      convert hLp.norm.pow 2 using 1
      · funext n
        exact (sq_norm_toLp_real (hY n)).symm
      · rw [sq_norm_toLp_real hR]
    exact le_of_tendsto hSqLim (Eventually.of_forall hYSq)
  · intro W hW hWL
    have hZero (n : ℕ) : (∫ ω, W ω * Y n ω ∂P.law) = 0 := by
      let D (i : ℕ) (ω : P.Sample) :=
        (W ω * F n i ω) * (noiseIncrement P (τ n i) (τ n (i+1)) ω).1 +
          (W ω * G n i ω) * (noiseIncrement P (τ n i) (τ n (i+1)) ω).2
      have hEach (i : ℕ) : Integrable (D i) P.law ∧ (∫ ω, D i ω ∂P.law) = 0 := by
        have hWt := hW.mono (monotone_noisePast P (hLower n i)) le_rfl
        have hA := (adapted_mul_noiseIncrement hN (hτ n (Nat.le_succ i))
          (hWt.mul (hF n i)) (hWL.integrable_mul (hFM n i))).1
        have hB := (adapted_mul_noiseIncrement hN (hτ n (Nat.le_succ i))
          (hWt.mul (hG n i)) (hWL.integrable_mul (hGM n i))).2
        refine ⟨hA.1.add hB.1, ?_⟩
        change (∫ ω, (W * F n i) ω * (noiseIncrement P (τ n i) (τ n (i+1)) ω).1 +
          (W * G n i) ω * (noiseIncrement P (τ n i) (τ n (i+1)) ω).2 ∂P.law) = 0
        rw [integral_add hA.1 hB.1, hA.2, hB.2, add_zero]
      have hEq (ω : P.Sample) : W ω * Y n ω = ∑ i ∈ Finset.range n, D i ω := by
        unfold Y brownianAdaptedUniformSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [D, F, G, τ]
        ring
      simp_rw [hEq]
      rw [integral_finsetSum _ (fun i _ => (hEach i).1)]
      simp only [(hEach _).2, Finset.sum_const_zero]
    have hIntLim : Tendsto (fun n => ∫ ω, W ω * Y n ω ∂P.law) atTop
        (𝓝 (∫ ω, W ω * R ω ∂P.law)) := by
      have hE : (fun n => ∫ ω, W ω * Y n ω ∂P.law) = fun n =>
          ⟪hWL.toLp W, (hY n).toLp (Y n)⟫_ℝ :=
        funext fun n => integral_mul_eq_real_L2_inner hWL (hY n)
      rw [hE, integral_mul_eq_real_L2_inner hWL hR]
      exact tendsto_const_nhds.inner hLp
    simp_rw [hZero] at hIntLim
    exact tendsto_nhds_unique hIntLim tendsto_const_nhds


end

end SineBetaTailTriviality

end
