module

public import SineBetaMom.PhaseEntranceIncrements
public import SineBetaMom.PhaseSpectralRegularization
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaMom

private theorem integral_weighted_sinePhaseGap_increment {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P) {β x y a t : ℝ}
    (hS : SolvesPhaseSDE P β 0) (hat : a ≤ t) {W : P.Sample → ℝ}
    (hW : @Measurable _ _ (noisePast P a) _ W) (hBound : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * ((P.phase y t ω - P.phase x t ω) -
      (P.phase y a ω - P.phase x a ω)) ∂P.law) =
      ((y-x)*(Real.exp (β*t/4)-Real.exp (β*a/4))) * ∫ ω, W ω ∂P.law := by
  have hMeas := hW.mono (noisePast_le_space hN a) le_rfl
  have hInt (r : ℝ) : Integrable (fun ω => W ω * (P.phase r t ω - P.phase r a ω)) P.law := by
    have h := (phaseIncrement_integrable_integral_eq (spectral := r) hN hS hat).1
    refine h.bdd_mul (c := 1) hMeas.aestronglyMeasurable ?_
    exact ae_of_all _ hBound
  have hMean (r : ℝ) :
      (∫ ω, W ω * (P.phase r t ω - P.phase r a ω) ∂P.law) =
        (r*(Real.exp (β*t/4)-Real.exp (β*a/4))) * ∫ ω, W ω ∂P.law := by
    have h := (integral_weighted_phaseIncrement_eq (spectral := r) hN hS hat hW hBound).2
    simp only [phaseDrift, zero_mul, sub_zero, integral_phaseSpectralDrift β r hat] at h
    rwa [integral_mul_const, mul_comm] at h
  have hEq : (fun ω => W ω * ((P.phase y t ω - P.phase x t ω) -
      (P.phase y a ω - P.phase x a ω))) =
      (fun ω => W ω * (P.phase y t ω - P.phase y a ω)) -
      (fun ω => W ω * (P.phase x t ω - P.phase x a ω)) := by
    funext ω
    simp only [Pi.sub_apply]
    ring
  rw [hEq, integral_sub' (hInt y) (hInt x), hMean y, hMean x]
  ring

/-- A pair of ordered phases at the entrance has an expected gap bounded by
its deterministic accumulated drift, uniformly in the anchor parameter. -/
theorem lintegral_sinePhaseGap_le_of_order {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β x y : ℝ} (hβ : 0 < β) (hxy : x ≤ y)
    (hS : SolvesPhaseSDE P β 0) (t : ℝ) :
    (∫⁻ ω, ENNReal.ofReal |P.phase y t ω - P.phase x t ω| ∂P.law) ≤
      ENNReal.ofReal ((y-x)*Real.exp (β*t/4)) := by
  let D (u : ℝ) (ω : P.Sample) := P.phase y u ω - P.phase x u ω
  let a (n : ℕ) := t-(n:ℝ)
  let M := (y-x)*Real.exp (β*t/4)
  have hM : 0 ≤ M := mul_nonneg (sub_nonneg.mpr hxy) (Real.exp_pos _).le
  have hOrd := ae_phase_order_of_solvesPhaseSDE hN hβ (by norm_num : (0:ℝ) ≤ 0) hS hxy
  have hD (u : ℝ) : @Measurable _ _ (noisePast P u) _ (D u) := ((hS y).1 u).sub ((hS x).1 u)
  have hGlob (u : ℝ) : Measurable (D u) := (hD u).mono (noisePast_le_space hN u) le_rfl
  have hA (n : ℕ) : a n ≤ t := sub_le_self _ (Nat.cast_nonneg _)
  have hAinf : Tendsto a atTop atBot :=
    tendsto_atBot_add_const_right _ t (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      |>.congr (fun n => by dsimp [a]; ring)
  suffices hE : ∀ ε : ℝ, 0 < ε →
      (∫⁻ ω, ENNReal.ofReal |D t ω| ∂P.law) ≤ ENNReal.ofReal (ε+M) by
    change (∫⁻ ω, ENNReal.ofReal |D t ω| ∂P.law) ≤ ENNReal.ofReal M
    have hLim : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε+M)) (𝓝[>] (0:ℝ))
        (𝓝 (ENNReal.ofReal M)) := by
      have hC : Continuous (fun ε : ℝ => ENNReal.ofReal (ε+M)) :=
        ENNReal.continuous_ofReal.comp (continuous_id.add continuous_const)
      simpa only [ContinuousWithinAt, zero_add] using hC.continuousWithinAt
        (s := Ioi (0:ℝ)) (x := (0:ℝ))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim
      (eventually_mem_nhdsWithin.mono fun ε hε => hE ε hε)
  intro ε hε
  let E (n : ℕ) : Set P.Sample := {ω | |D (a n) ω| ≤ ε}
  let W (n : ℕ) : P.Sample → ℝ := (E n).indicator (fun _ => 1)
  have hW (n : ℕ) : @Measurable _ _ (noisePast P (a n)) _ (W n) :=
    measurable_const.indicator (measurableSet_le (continuous_abs.measurable.comp (hD (a n))) measurable_const)
  have hWG (n : ℕ) : Measurable (W n) := (hW n).mono (noisePast_le_space hN (a n)) le_rfl
  have hWbound (n : ℕ) (ω : P.Sample) : |W n ω| ≤ 1 := by
    by_cases hω : ω ∈ E n <;> simp [W, hω]
  have hWnonneg (n : ℕ) (ω : P.Sample) : 0 ≤ W n ω := by
    by_cases hω : ω ∈ E n <;> simp [W, hω]
  have hSmall (n : ℕ) (ω : P.Sample) : |W n ω * D (a n) ω| ≤ ε := by
    by_cases hω : ω ∈ E n
    · have hω' : |D (a n) ω| ≤ ε := hω
      simpa [W, hω] using hω'
    · simpa [W, hω] using hε.le
  have hIntW (n : ℕ) : Integrable (W n) P.law :=
    Integrable.of_bound (hWG n).aestronglyMeasurable 1 (ae_of_all _ (hWbound n))
  have hAt (n : ℕ) : Integrable (fun ω => W n ω * D (a n) ω) P.law :=
    Integrable.of_bound ((hWG n).mul (hGlob (a n))).aestronglyMeasurable ε (ae_of_all _ (hSmall n))
  have hBt (n : ℕ) : Integrable (fun ω => W n ω * (D t ω - D (a n) ω)) P.law := by
    have h (r : ℝ) := (phaseIncrement_integrable_integral_eq (spectral := r) hN hS (hA n)).1
    apply ((h y).sub (h x) |>.bdd_mul (hWG n).aestronglyMeasurable
      (ae_of_all _ (hWbound n))).congr
    apply ae_of_all
    intro ω
    dsimp [D]
    ring
  have hDtEq (n : ℕ) : (fun ω => W n ω * D t ω) =
      (fun ω => W n ω * (D t ω - D (a n) ω)) + fun ω => W n ω * D (a n) ω := by
    funext ω
    rw [Pi.add_apply]
    ring
  have hDt (n : ℕ) : Integrable (fun ω => W n ω * D t ω) P.law := by
    rw [hDtEq n]
    exact (hBt n).add (hAt n)
  have hEach (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (W n ω * D t ω) ∂P.law) ≤ ENNReal.ofReal (ε+M) := by
    have hAE : ∀ᵐ ω ∂P.law, 0 ≤ W n ω * D t ω := hOrd.mono fun ω hω =>
      mul_nonneg (hWnonneg n ω) (sub_nonneg.mpr (hω t))
    rw [← ofReal_integral_eq_lintegral_ofReal (hDt n) hAE, hDtEq n,
      integral_add' (hBt n) (hAt n)]
    apply ENNReal.ofReal_le_ofReal
    have hStart : (∫ ω, W n ω * D (a n) ω ∂P.law) ≤ ε := by
      simpa using integral_mono (hAt n) (integrable_const ε)
        (fun ω => (le_abs_self _).trans (hSmall n ω))
    have hWeight : (∫ ω, W n ω ∂P.law) ≤ 1 := by
      simpa using integral_mono (hIntW n) (integrable_const (1:ℝ))
        (fun ω => (le_abs_self _).trans (hWbound n ω))
    have hMean := integral_weighted_sinePhaseGap_increment (x := x) (y := y) hN hS (hA n)
      (hW n) (hWbound n)
    change (∫ ω, W n ω * (D t ω - D (a n) ω) ∂P.law) = _ at hMean
    rw [hMean]
    have hExp : Real.exp (β * a n / 4) ≤ Real.exp (β*t/4) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA n) hβ.le) (by norm_num))
    have hDrift : 0 ≤ (y-x)*(Real.exp (β*t/4)-Real.exp (β*a n/4)) :=
      mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hExp)
    have hDriftM : (y-x)*(Real.exp (β*t/4)-Real.exp (β*a n/4)) ≤ M :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (sub_nonneg.mpr hxy)
    have hUp := (mul_le_of_le_one_right hDrift hWeight).trans hDriftM
    linarith
  have hLim : ∀ᵐ ω ∂P.law, Tendsto (fun n =>
      ENNReal.ofReal (W n ω * D t ω)) atTop (𝓝 (ENNReal.ofReal |D t ω|)) := by
    filter_upwards [hOrd, (hS x).2.1, (hS y).2.1] with ω hO hx hy
    have hZero : Tendsto (fun n => D (a n) ω) atTop (𝓝 0) := by
      simpa [D] using (hy.2.comp hAinf).sub (hx.2.comp hAinf)
    have hEv : ∀ᶠ n in atTop, ω ∈ E n := by
      filter_upwards [hZero.abs.eventually_lt_const (by simpa using hε : |(0:ℝ)| < ε)] with n hn
      exact hn.le
    apply tendsto_const_nhds.congr'
    filter_upwards [hEv] with n hn
    rw [abs_of_nonneg (sub_nonneg.mpr (hO t) : 0 ≤ D t ω)]
    simp [W, hn, D]
  have hEq : (fun ω => ENNReal.ofReal |D t ω|) =ᵐ[P.law]
      fun ω => liminf (fun n => ENNReal.ofReal (W n ω * D t ω)) atTop :=
    hLim.mono fun _ h => h.liminf_eq.symm
  rw [lintegral_congr_ae hEq]
  exact (lintegral_liminf_le (fun n => ((hWG n).mul (hGlob t)).ennreal_ofReal)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hEach).frequently)

/-- The entrance error of a native relative phase is bounded uniformly in
the anchor by the offset times the deterministic entrance clock. -/
theorem lintegral_sinePhaseRelative_abs_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    (r y t : ℝ) :
    (∫⁻ ω, ENNReal.ofReal |P.phase (r+y) t ω - P.phase r t ω| ∂P.law) ≤
      ENNReal.ofReal (|y| * Real.exp (β*t/4)) := by
  by_cases hy : 0 ≤ y
  · simpa only [add_sub_cancel_left, abs_of_nonneg hy] using
      lintegral_sinePhaseGap_le_of_order hN hβ (show r ≤ r+y by linarith) hS t
  · have h := lintegral_sinePhaseGap_le_of_order hN hβ (show r+y ≤ r by linarith) hS t
    simpa only [sub_add_cancel_left, abs_sub_comm (P.phase r t _) (P.phase (r+y) t _),
      abs_of_neg (lt_of_not_ge hy)] using h

end SineBetaTailTriviality

end
