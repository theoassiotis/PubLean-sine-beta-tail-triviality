module

public import SineBetaMom.PhaseTimeTranslationDriver
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Translating time in the drift multiplies the spectral forcing by the
exponential factor from the phase equation. -/
theorem phaseDrift_add_time (β δ spectral t s p : ℝ) :
    phaseDrift β δ spectral (t+s) p =
      phaseDrift β δ (spectral * Real.exp (β*s/4)) t p := by
  unfold phaseDrift
  rw [show β*(t+s)/4 = β*t/4 + β*s/4 by ring, Real.exp_add]
  ring

theorem phaseTimeTranslate_spectral_cancel (β s spectral : ℝ) :
    spectral * Real.exp (β*s/4) * Real.exp (-(β*s/4)) = spectral := by
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem phaseTimeTranslate_spectral_cancel_neg (β s spectral : ℝ) :
    spectral * Real.exp (-(β*s/4)) * Real.exp (β*s/4) = spectral := by
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem integral_phaseDrift_phaseModelTimeTranslate
    (P : PhaseModel) (β δ spectral s : ℝ) {a b : ℝ} (hab : a ≤ b) (ω : P.Sample) :
    (∫ t in Icc a b, phaseDrift β δ spectral t ((phaseModelTimeTranslate P β s).phase spectral t ω)) =
      ∫ t in Icc (a+s) (b+s), phaseDrift β δ (spectral * Real.exp (-(β*s/4))) t
        (P.phase (spectral * Real.exp (-(β*s/4))) t ω) := by
  let spectral' := spectral * Real.exp (-(β*s/4))
  let f (t : ℝ) := phaseDrift β δ spectral' t (P.phase spectral' t ω)
  calc
    _ = ∫ t in Icc a b, f (t+s) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      change phaseDrift β δ spectral t (P.phase spectral' (t+s) ω) =
        phaseDrift β δ spectral' (t+s) (P.phase spectral' (t+s) ω)
      rw [phaseDrift_add_time, show spectral' * Real.exp (β*s/4) = spectral
        from phaseTimeTranslate_spectral_cancel_neg β s spectral]
    _ = ∫ t in Icc (a+s) (b+s), f t := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_of_le (add_le_add hab (le_refl s))]
      exact intervalIntegral.integral_comp_add_right f s

/-- The actual uniform left sums agree on the translated partition for
every mesh size. -/
theorem phaseNoiseSum_phaseModelTimeTranslate
    (P : PhaseModel) (β spectral s a b : ℝ) (n : ℕ) (ω : P.Sample) :
    phaseNoiseSum (phaseModelTimeTranslate P β s) spectral a b n ω =
      phaseNoiseSum P (spectral * Real.exp (-(β*s/4))) (a+s) (b+s) n ω := by
  let τ (i : ℕ) : ℝ := a + (i : ℝ)*((b-a)/(n : ℝ))
  let τ' (i : ℕ) : ℝ := (a+s) + (i : ℝ)*(((b+s)-(a+s))/(n : ℝ))
  have hτ (i : ℕ) : τ i + s = τ' i := by
    unfold τ τ'
    rw [add_sub_add_right_eq_sub]
    ring
  unfold phaseNoiseSum
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [noiseIncrement_phaseModelTimeTranslate]
  change
    (Real.cos (P.phase (spectral * Real.exp (-(β*s/4))) (τ i+s) ω) - 1) *
        (noiseIncrement P (τ i+s) (τ (i+1)+s) ω).1 +
      Real.sin (P.phase (spectral * Real.exp (-(β*s/4))) (τ i+s) ω) *
        (noiseIncrement P (τ i+s) (τ (i+1)+s) ω).2 =
    (Real.cos (P.phase (spectral * Real.exp (-(β*s/4))) (τ' i) ω) - 1) *
        (noiseIncrement P (τ' i) (τ' (i+1)) ω).1 +
      Real.sin (P.phase (spectral * Real.exp (-(β*s/4))) (τ' i) ω) *
        (noiseIncrement P (τ' i) (τ' (i+1)) ω).2
  rw [hτ i, hτ (i+1)]

/-- Translation preserves the original strong solution contract, including
the negative-infinity entrance and all deterministic left-point sums. -/
theorem solvesPhaseSDE_phaseModelTimeTranslate {P : PhaseModel} {β δ : ℝ}
    (hP : SolvesPhaseSDE P β δ) (s : ℝ) :
    SolvesPhaseSDE (phaseModelTimeTranslate P β s) β δ := by
  intro spectral
  let spectral' := spectral * Real.exp (-(β*s/4))
  obtain ⟨hAdapt,hPath,hSDE⟩ := hP spectral'
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [noisePast_phaseModelTimeTranslate]
    exact hAdapt (t+s)
  · have hT : Tendsto (fun t : ℝ => t+s) atBot atBot := by
      apply tendsto_atBot.2
      intro c
      exact (eventually_le_atBot (c-s)).mono fun t ht => (le_sub_iff_add_le.mp ht)
    filter_upwards [hPath] with ω hω
    exact ⟨hω.1.comp (continuous_id.add continuous_const), hω.2.comp hT⟩
  · intro a b hab
    simp_rw [integral_phaseDrift_phaseModelTimeTranslate P β δ spectral s hab,
      phaseNoiseSum_phaseModelTimeTranslate P β spectral s a b]
    exact hSDE (a+s) (b+s) (add_le_add hab (le_refl s))

end SineBetaMom

end
