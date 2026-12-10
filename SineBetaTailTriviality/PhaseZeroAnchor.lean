module

public import SineBetaTailTriviality.PhaseRotation
public import SineBetaMom.PhaseEntranceUniqueness
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaMom

/-- Replace just the zero spectral phase by the identically zero path. -/
noncomputable def phaseWithZeroAnchor (P : PhaseModel) (r t : ℝ) (ω : P.Sample) : ℝ :=
  if r = 0 then 0 else P.phase r t ω

@[simp] theorem phaseWithZeroAnchor_zero (P : PhaseModel) :
    phaseWithZeroAnchor P 0 = fun _ _ => 0 := by
  funext t ω
  simp only [phaseWithZeroAnchor, ite_true]

theorem phaseWithZeroAnchor_ne_zero (P : PhaseModel) {r : ℝ} (hr : r ≠ 0) :
    phaseWithZeroAnchor P r = P.phase r := by
  funext t ω
  simp only [phaseWithZeroAnchor, hr, ite_false]

set_option backward.isDefEq.respectTransparency false in
/-- The identically zero spectral phase solves the same equation, including its entrance. -/
theorem solvesPhaseSDE_phaseWithZeroAnchor {P : PhaseModel} {β δ : ℝ}
    (hS : SolvesPhaseSDE P β δ) :
    SolvesPhaseSDE (phaseWithSameNoise P (phaseWithZeroAnchor P)) β δ := by
  intro r
  by_cases hr : r = 0
  · subst r
    refine ⟨?_, ?_, ?_⟩
    · intro t
      simp only [phaseWithSameNoise, phaseWithZeroAnchor_zero]
      exact measurable_const
    · exact Eventually.of_forall fun ω => by
        simp only [phaseWithSameNoise, phaseWithZeroAnchor_zero]
        exact ⟨continuous_const, tendsto_const_nhds⟩
    · intro a b hab
      convert! (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) using 1
      funext n
      simp only [phaseWithSameNoise, phaseWithZeroAnchor_zero, phaseDrift, phaseNoiseSum,
        zero_mul, Real.sin_zero, Real.cos_zero, sub_self, mul_zero, add_zero,
        Finset.sum_const_zero, integral_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
      convert! (lintegral_zero (μ := P.law))
  · convert! hS r using 1 <;> simp only [phaseWithSameNoise, phaseWithZeroAnchor_ne_zero P hr,
      phaseNoiseSum, noiseIncrement]

/-- Entrance uniqueness fixes the native zero phase simultaneously at all times. -/
theorem ae_phase_zero_of_nonneg_tilt {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β δ : ℝ} (hδ : 0 ≤ δ) (hS : SolvesPhaseSDE P β δ) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, P.phase 0 t ω = 0 := by
  simpa only [phaseWithZeroAnchor, ite_true] using
    ae_phase_eq_of_same_noise_entrance hN hδ hS (solvesPhaseSDE_phaseWithZeroAnchor hS) 0

/-- Zero-tilt specialization used to anchor both signs of spectral offsets. -/
theorem ae_sinePhase_zero {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, P.phase 0 t ω = 0 :=
  ae_phase_zero_of_nonneg_tilt hN le_rfl hS


/-- Once the zero phase has been identified, every nonempty rotated mesh sum
is exactly the original driver increment, by telescoping. -/
theorem sinePhaseRotatedNoiseSum_zero_eq {P : PhaseModel} {ω : P.Sample}
    (hω : ∀ t : ℝ, P.phase 0 t ω = 0) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    sinePhaseRotatedNoiseSum P 0 a b n ω = noiseIncrement P a b ω := by
  let t := phaseEulerUniformGrid a b n
  unfold sinePhaseRotatedNoiseSum
  dsimp only
  simp only [hω, Real.cos_zero, Real.sin_zero, neg_zero, brownianPlanarOrthogonal,
    Bool.false_eq_true, ite_false, one_mul, zero_mul, sub_zero, zero_add]
  change (∑ i ∈ Finset.range n, noiseIncrement P (t i) (t (i+1)) ω) = _
  simp only [noiseIncrement]
  calc
    _ = P.noise (t n) ω-P.noise (t 0) ω := Finset.sum_range_sub (fun j => P.noise (t j) ω) n
    _ = _ := by rw [show t n = b from phaseEulerUniformGrid_last a b hn,
      show t 0 = a from phaseEulerUniformGrid_zero a b n]

/-- At spectral anchor zero the native rotated driver is the original driver. -/
theorem ae_sinePhaseRotatedIncrement_zero_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β a b : ℝ} (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    sinePhaseRotatedIncrement hN hS 0 hab =ᵐ[P.law] noiseIncrement P a b := by
  have hRot := tendstoInMeasure_sinePhaseRotatedNoiseSum hN hS 0 hab
  have hConst : TendstoInMeasure P.law (fun _ : ℕ => noiseIncrement P a b) atTop
      (noiseIncrement P a b) := by
    intro ε hε
    simp [not_le_of_gt hε]
  have hMesh : ∀ᶠ n : ℕ in atTop,
      sinePhaseRotatedNoiseSum P 0 a b n =ᵐ[P.law] noiseIncrement P a b := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    filter_upwards [ae_sinePhase_zero hN hS] with ω hω
    exact sinePhaseRotatedNoiseSum_zero_eq hω a b hn
  have hR := hRot.congr' hMesh EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique hR hConst

end SineBetaTailTriviality
end
