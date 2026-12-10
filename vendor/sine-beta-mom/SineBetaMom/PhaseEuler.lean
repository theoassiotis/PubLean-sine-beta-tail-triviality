module

public import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set

namespace SineBetaMom

/-- Exact antiderivative of the spectral part of the phase drift. -/
noncomputable def phaseEulerSpectral (β spectral t : ℝ) : ℝ :=
  spectral * Real.exp (β * t / 4)

theorem hasDerivAt_phaseEulerSpectral (β spectral t : ℝ) :
    HasDerivAt (phaseEulerSpectral β spectral)
      (spectral * (β / 4) * Real.exp (β * t / 4)) t := by
  unfold phaseEulerSpectral
  have h := (((hasDerivAt_id t).const_mul β).div_const 4).exp.const_mul spectral
  simp only [id_eq] at h
  convert h using 1
  ring

theorem integral_phaseEulerSpectral_drift (β spectral a b : ℝ) (hab : a ≤ b) :
    (∫ t in Icc a b, spectral * (β / 4) * Real.exp (β * t / 4)) =
      phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_deriv_eq_sub' (phaseEulerSpectral β spectral)
  · funext t
    exact (hasDerivAt_phaseEulerSpectral β spectral t).deriv
  · intro t _
    exact (hasDerivAt_phaseEulerSpectral β spectral t).differentiableAt
  · apply Continuous.continuousOn
    fun_prop

/-- A frozen phase step integrates the deterministic spectral term
exactly and freezes only the phase-dependent coefficients. -/
noncomputable def phaseEulerStep (P : PhaseModel) (β δ spectral a b x : ℝ)
    (ω : P.Sample) : ℝ :=
  phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a -
    δ * Real.sin x * (b - a) +
    ((Real.cos x - 1) * (noiseIncrement P a b ω).1 +
      Real.sin x * (noiseIncrement P a b ω).2)

@[simp] theorem phaseEulerStep_self (P : PhaseModel) (β δ spectral a x : ℝ) (ω : P.Sample) :
    phaseEulerStep P β δ spectral a a x ω = 0 := by
  simp [phaseEulerStep, noiseIncrement]

/-- If the phase stays frozen, splitting a step leaves its value unchanged. -/
theorem phaseEulerStep_add (P : PhaseModel) (β δ spectral a b c x : ℝ) (ω : P.Sample) :
    phaseEulerStep P β δ spectral a b x ω + phaseEulerStep P β δ spectral b c x ω =
      phaseEulerStep P β δ spectral a c x ω := by
  simp only [phaseEulerStep, noiseIncrement, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The first n steps of a deterministic grid telescope at a fixed phase. -/
theorem sum_phaseEulerStep (P : PhaseModel) (β δ spectral x : ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (ω : P.Sample) :
    (∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (τ (i+1)) x ω) =
      phaseEulerStep P β δ spectral (τ 0) (τ n) x ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, phaseEulerStep_add]

theorem measurable_phaseEulerStep_past {P : PhaseModel} {a b t β δ spectral : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) {x : P.Sample → ℝ}
    (hx : @Measurable P.Sample ℝ (noisePast P t) _ x) :
    @Measurable P.Sample ℝ (noisePast P t) _
      (fun ω => phaseEulerStep P β δ spectral a b (x ω) ω) := by
  have hInc := measurable_noiseIncrement_past P hab hbt
  have hSin := Real.continuous_sin.measurable.comp hx
  have hCos := (Real.continuous_cos.measurable.comp hx).sub_const 1
  exact (measurable_const.sub ((hSin.const_mul δ).mul_const (b-a))).add
    ((hCos.mul hInc.fst).add (hSin.mul hInc.snd))

/-- Euler values at the deterministic grid points. -/
noncomputable def phaseEulerGrid (P : PhaseModel) (β δ spectral : ℝ) (τ : ℕ → ℝ)
    (x₀ : P.Sample → ℝ) : ℕ → P.Sample → ℝ
  | 0 => x₀
  | i+1 => fun ω =>
    let x := phaseEulerGrid P β δ spectral τ x₀ i ω
    x + phaseEulerStep P β δ spectral (τ i) (τ (i+1)) x ω

theorem measurable_phaseEulerGrid_past {P : PhaseModel} {β δ spectral : ℝ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀) (i : ℕ) :
    @Measurable P.Sample ℝ (noisePast P (τ i)) _ (phaseEulerGrid P β δ spectral τ x₀ i) := by
  induction i with
  | zero => exact hx₀
  | succ i ih =>
    have h := hτ (Nat.le_succ i)
    have hx := ih.mono (monotone_noisePast P h) le_rfl
    exact hx.add (measurable_phaseEulerStep_past h le_rfl hx)

theorem phaseEulerGrid_eq_sum (P : PhaseModel) (β δ spectral : ℝ) (τ : ℕ → ℝ)
    (x₀ : P.Sample → ℝ) (n : ℕ) (ω : P.Sample) :
    phaseEulerGrid P β δ spectral τ x₀ n ω =
      x₀ ω + ∑ i ∈ Finset.range n,
        phaseEulerStep P β δ spectral (τ i) (τ (i+1))
          (phaseEulerGrid P β δ spectral τ x₀ i ω) ω := by
  induction n with
  | zero => simp [phaseEulerGrid]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    rfl

/-- The time used in a partially completed Euler cell. -/
def phaseEulerClampedTime (τ : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  max (τ i) (min t (τ (i+1)))

theorem continuous_phaseEulerClampedTime (τ : ℕ → ℝ) (i : ℕ) :
    Continuous (phaseEulerClampedTime τ i) :=
  continuous_const.max (continuous_id.min continuous_const)

@[simp] theorem phaseEulerClampedTime_of_le_left {τ : ℕ → ℝ} {i : ℕ} {t : ℝ}
    (ht : t ≤ τ i) : phaseEulerClampedTime τ i t = τ i :=
  max_eq_left ((min_le_left _ _).trans ht)

theorem phaseEulerClampedTime_of_le_right {τ : ℕ → ℝ} (hτ : Monotone τ) {i : ℕ} {t : ℝ}
    (ht : τ (i+1) ≤ t) : phaseEulerClampedTime τ i t = τ (i+1) := by
  unfold phaseEulerClampedTime
  rw [min_eq_right ht, max_eq_right (hτ (Nat.le_succ i))]

/-- Continuous clamped interpolation of the first n Euler steps. -/
noncomputable def phaseEulerInterpolated (P : PhaseModel) (β δ spectral : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x₀ : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) : ℝ :=
  x₀ ω + ∑ i ∈ Finset.range n,
    phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i t)
      (phaseEulerGrid P β δ spectral τ x₀ i ω) ω

theorem phaseEulerInterpolated_at_grid {P : PhaseModel} {β δ spectral : ℝ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (x₀ : P.Sample → ℝ) {j n : ℕ} (hjn : j ≤ n) (ω : P.Sample) :
    phaseEulerInterpolated P β δ spectral τ n x₀ (τ j) ω =
      phaseEulerGrid P β δ spectral τ x₀ j ω := by
  rw [phaseEulerGrid_eq_sum]
  unfold phaseEulerInterpolated
  congr 1
  calc
    _ = ∑ i ∈ Finset.range j,
          phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i (τ j))
            (phaseEulerGrid P β δ spectral τ x₀ i ω) ω := by
      symm
      apply Finset.sum_subset (Finset.range_mono hjn)
      intro i _ hi
      have hij : j ≤ i := le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
      rw [phaseEulerClampedTime_of_le_left (hτ hij), phaseEulerStep_self]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [phaseEulerClampedTime_of_le_right hτ (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))]

theorem measurable_phaseEulerInterpolated_past {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀) (n : ℕ) {t : ℝ} (ht : τ 0 ≤ t) :
    @Measurable P.Sample ℝ (noisePast P t) _
      (phaseEulerInterpolated P β δ spectral τ n x₀ t) := by
  let : MeasurableSpace P.Sample := noisePast P t
  apply (hx₀.mono (monotone_noisePast P ht) le_rfl).add
  apply Finset.measurable_sum
  intro i _
  by_cases hit : τ i ≤ t
  · have hLeft : τ i ≤ phaseEulerClampedTime τ i t := le_max_left _ _
    have hRight : phaseEulerClampedTime τ i t ≤ t :=
      max_le hit (min_le_left _ _)
    exact measurable_phaseEulerStep_past hLeft hRight <|
      (measurable_phaseEulerGrid_past hτ hx₀ i).mono (monotone_noisePast P hit) le_rfl
  · have hEq : (fun ω => phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i t)
        (phaseEulerGrid P β δ spectral τ x₀ i ω) ω) = fun _ => 0 := by
      funext ω
      rw [phaseEulerClampedTime_of_le_left (le_of_not_ge hit), phaseEulerStep_self]
    rw [hEq]
    exact measurable_const

theorem continuous_phaseEulerInterpolated {P : PhaseModel} {β δ spectral : ℝ}
    (τ : ℕ → ℝ) (n : ℕ) (x₀ : P.Sample → ℝ) (ω : P.Sample)
    (hω : Continuous (fun t => P.noise t ω)) :
    Continuous (fun t => phaseEulerInterpolated P β δ spectral τ n x₀ t ω) := by
  unfold phaseEulerInterpolated
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  have hC := continuous_phaseEulerClampedTime τ i
  have hI : Continuous (fun t => noiseIncrement P (τ i) (phaseEulerClampedTime τ i t) ω) :=
    (hω.comp hC).sub continuous_const
  have hS : Continuous (phaseEulerSpectral β spectral) := by unfold phaseEulerSpectral; fun_prop
  exact (((hS.comp hC).sub continuous_const).sub (continuous_const.mul (hC.sub continuous_const))).add
    ((continuous_const.mul hI.fst).add (continuous_const.mul hI.snd))

/-- Every finite Euler interpolant has continuous paths on the same
full-measure continuity event as the driver. -/
theorem ae_continuous_phaseEulerInterpolated {P : PhaseModel} (hNoise : IsBrownianNoise P)
    (β δ spectral : ℝ) (τ : ℕ → ℝ) (x₀ : P.Sample → ℝ) :
    ∀ᵐ ω ∂P.law, ∀ n, Continuous (fun t => phaseEulerInterpolated P β δ spectral τ n x₀ t ω) :=
  hNoise.2.1.mono fun ω hω n => continuous_phaseEulerInterpolated τ n x₀ ω hω.1

end SineBetaMom

end
