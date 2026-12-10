module

public import SineBetaTailTriviality.ProofInputs
public import SineBetaDLR.ConfigurationLaws
public import SineBetaDLR.DilationLaws
public import SineBetaDLR.DilationMoments
public import SineBetaDLR.VagueLocalConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Finitely many exceptions do not spoil a summable geometric majorant. -/
theorem ennreal_tsum_lt_top_of_eventually_le_geometric {f : ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (hf : ∀ n, f n < ⊤) (hr : r < 1) (hBound : ∀ᶠ n : ℕ in atTop, f n ≤ r ^ n) :
    (∑' n, f n) < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBound
  let g : ℕ → ℝ≥0∞ := fun n => if n < N then f n else 0
  have hg : (∑' n, g n) = ∑ n ∈ Finset.range N, f n := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp [g, show ¬n < N from fun h => hn (Finset.mem_range.mpr h)])]
    apply Finset.sum_congr rfl
    intro n hn
    simp [g, Finset.mem_range.mp hn]
  have hfg (n : ℕ) : f n ≤ g n + r ^ n := by
    by_cases hn : n < N
    · simp only [g, ite_eq_left hn]
      exact le_add_of_nonneg_right bot_le
    · simp only [g, ite_eq_right hn, zero_add]
      exact hN n (Nat.le_of_not_gt hn)
  apply (ENNReal.tsum_le_tsum hfg).trans_lt
  rw [ENNReal.tsum_add, hg]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun n _ => hf n),
    tsum_geometric_lt_top.mpr hr⟩

/-- An eventual geometric count tail of rate less than one quarter gives
the exact exponential moment used by the paper. -/
theorem lintegral_four_pow_lt_top_of_geometric_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {N : Ω → ℕ} (hN : Measurable N) {q : ℝ≥0∞} (hq : 4 * q < 1)
    (hTail : ∀ᶠ n : ℕ in atTop, μ {ω | n ≤ N ω} ≤ q ^ n) :
    (∫⁻ ω, (4 : ℝ≥0∞) ^ N ω ∂μ) < ⊤ := by
  have hm : Measurable (fun n : ℕ => (4 : ℝ≥0∞) ^ n) := measurable_of_countable _
  rw [← lintegral_map hm hN, lintegral_countable']
  apply ennreal_tsum_lt_top_of_eventually_le_geometric
    (r := (4 : ℝ≥0∞) * q)
  · intro n
    exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
  · exact hq
  · filter_upwards [hTail] with n hn
    rw [Measure.map_apply hN (measurableSet_singleton n)]
    calc
      (4 : ℝ≥0∞) ^ n * μ (N ⁻¹' {n}) ≤ 4 ^ n * μ {ω | n ≤ N ω} := by
        gcongr
        intro ω hω
        exact le_of_eq (show n = N ω from hω.symm)
      _ ≤ 4 ^ n * q ^ n := mul_le_mul_of_nonneg_left hn bot_le
      _ = (4 * q) ^ n := (mul_pow _ _ _).symm

/-- An explicit fixed-interval overcrowding hypothesis. The
rate may depend on the interval, and only the eventual tail is required. -/
def CenteredIntervalGeometricCountTail (P : PointProcess) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ q : ℝ≥0∞, 4 * q < 1 ∧
    ∀ᶠ n : ℕ in atTop,
      (P : Measure Configuration) {γ | n ≤ γ.count (Icc (-R) R)} ≤ q ^ n

                                                                       
                                                            
theorem localCountExponentialMoment_of_interval_geometric_tail {P : PointProcess}
    (hTail : CenteredIntervalGeometricCountTail P) : LocalCountExponentialMoment P := by
  intro W
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp W.bounded
  let R := max 1 C
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hSub : W.carrier ⊆ Icc (-R) R := by
    intro x hx
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (hC x hx).trans (le_max_right 1 C)
  obtain ⟨q, hq, hqTail⟩ := hTail R hR
  have hI := lintegral_four_pow_lt_top_of_geometric_tail (P : Measure Configuration)
    (Configuration.measurable_count measurableSet_Icc) hq hqTail
  apply lt_of_le_of_lt (lintegral_mono fun γ => ?_) hI
  apply pow_le_pow_right₀ (by norm_num : 1 ≤ (4 : ℝ≥0∞))
  have hh : (γ.count W.carrier : ℝ≥0∞) ≤ γ.count (Icc (-R) R) := by
    rw [← γ.measure_eq_count W.measurable W.bounded,
      ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact measure_mono hSub
  exact_mod_cast hh

/-- A geometric tail already stated on every bounded Borel window is an
immediate sufficient condition for the exact local exponential-moment input. -/
theorem localCountExponentialMoment_of_geometric_tail {P : PointProcess}
    (hTail : ∀ W : BoundedRegion, ∃ q : ℝ≥0∞, 4 * q < 1 ∧
      ∀ᶠ n : ℕ in atTop, (P : Measure Configuration) {γ | n ≤ γ.count W.carrier} ≤ q ^ n) :
    LocalCountExponentialMoment P := by
  intro W
  obtain ⟨q, hq, hqTail⟩ := hTail W
  exact lintegral_four_pow_lt_top_of_geometric_tail (P : Measure Configuration)
    (Configuration.measurable_count W.measurable) hq hqTail

/-- The Holcomb–Valkó upper-tail profile eventually beats a geometric rate
strictly smaller than one quarter. This is only a deterministic estimate. -/
theorem eventually_overcrowding_profile_le_eighth_pow {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-c * (n : ℝ)^2 * Real.log n + C * (n : ℝ)^2)) ≤
        (1/8 : ℝ≥0∞) ^ n := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually (eventually_ge_atTop ((C+1)/c)),
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (Real.log 8))] with n hnLog hn
  have hCoef : C+1 ≤ c * Real.log (n : ℝ) := by
    have hh := (div_le_iff₀ hc).mp hnLog
    nlinarith
  have hMain := mul_le_mul_of_nonneg_right hCoef (sq_nonneg (n : ℝ))
  have hSq : (n : ℝ) * Real.log 8 ≤ (n : ℝ)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn)]
  have hExp : -c * (n : ℝ)^2 * Real.log n + C * (n : ℝ)^2 ≤
      -(n : ℝ) * Real.log 8 := by nlinarith
  have hPower : Real.exp (-(n : ℝ) * Real.log 8) = (1/8 : ℝ)^n := by
    rw [show -(n : ℝ) * Real.log 8 = (n : ℝ) * (-Real.log 8) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    simp only [one_div]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * Real.log 8)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
    _ = (1/8 : ℝ≥0∞)^n := by
      rw [hPower, ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
      norm_num

/-- The fixed-window Holcomb–Valkó asymptotic upper bound is a sufficient
external premise for the required fourth-base exponential count moment. -/
theorem lintegral_four_pow_lt_top_of_overcrowding_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {N : Ω → ℕ} (hN : Measurable N) {c C : ℝ} (hc : 0 < c)
    (hTail : ∀ᶠ n : ℕ in atTop, μ {ω | n ≤ N ω} ≤
      ENNReal.ofReal (Real.exp (-c * (n : ℝ)^2 * Real.log n + C * (n : ℝ)^2))) :
    (∫⁻ ω, (4 : ℝ≥0∞) ^ N ω ∂μ) < ⊤ := by
  apply lintegral_four_pow_lt_top_of_geometric_tail μ hN
    (q := (1/8 : ℝ≥0∞)) (by
      rw [one_div, ← div_eq_mul_inv]
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num)
  filter_upwards [hTail, eventually_overcrowding_profile_le_eighth_pow (C := C) hc]
    with n hn hProfile
  exact hn.trans hProfile

/-- The quantitative upper half of Holcomb–Valkó Theorem 1, stated at
intensity one on fixed centered intervals. Its proof remains external here. -/
def CenteredIntervalHolcombValkoTail (β : ℝ) (P : PointProcess) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop,
      (P : Measure Configuration) {γ | n ≤ γ.count (Icc (-R) R)} ≤
        ENNReal.ofReal (Real.exp (-(β/2) * (n : ℝ)^2 * Real.log n + C * (n : ℝ)^2))

theorem centeredIntervalGeometricCountTail_of_holcombValko {β : ℝ} (hβ : 0 < β)
    {P : PointProcess} (hTail : CenteredIntervalHolcombValkoTail β P) :
    CenteredIntervalGeometricCountTail P := by
  intro R hR
  obtain ⟨C, hC⟩ := hTail R hR
  refine ⟨1/8, ?_, ?_⟩
  · rw [one_div, ← div_eq_mul_inv]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

  filter_upwards [hC, eventually_overcrowding_profile_le_eighth_pow (C := C) (half_pos hβ)]
    with n hn hProfile
  exact hn.trans hProfile

                                                                      
                                                                            
theorem localCountExponentialMoment_of_holcombValko {β : ℝ} (hβ : 0 < β)
    {P : PointProcess} (hTail : CenteredIntervalHolcombValkoTail β P) :
    LocalCountExponentialMoment P :=
  localCountExponentialMoment_of_interval_geometric_tail
    (centeredIntervalGeometricCountTail_of_holcombValko hβ hTail)

/-- The usual fixed positive interval formulation of the quantitative
Holcomb–Valkó upper tail. This remains an explicit external premise. -/
def RightIntervalHolcombValkoTail (β : ℝ) (P : PointProcess) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop,
      (P : Measure Configuration) {γ | n ≤ γ.count (Icc 0 L)} ≤
        ENNReal.ofReal (Real.exp (-(β/2) * (n : ℝ)^2 * Real.log n + C * (n : ℝ)^2))

/-- Regard the spatial dilation as a probability law on the same carrier. -/
noncomputable def dilatedPointProcess (P : PointProcess) (s : ℝ) (hs : 0 < s) : PointProcess :=
  ⟨(P : Measure Configuration).map (Configuration.dilate s hs), inferInstance⟩

/-- A count on a fixed raw interval is the same count on its rescaled interval. -/
theorem rightIntervalHolcombValkoTail_of_dilation {β : ℝ} {P : PointProcess}
    (s : ℝ) (hs : 0 < s) (hTail : RightIntervalHolcombValkoTail β (dilatedPointProcess P s hs)) :
    RightIntervalHolcombValkoTail β P := by
  intro L hL
  obtain ⟨C, hC⟩ := hTail (s * L) (mul_pos hs hL)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEvent : MeasurableSet {γ : Configuration | n ≤ γ.count (Icc 0 (s * L))} :=
    measurableSet_le measurable_const (Configuration.measurable_count measurableSet_Icc)
  have hCount (γ : Configuration) : (γ.dilate s hs).count (Icc 0 (s * L)) =
      γ.count (Icc 0 L) := by
    unfold Configuration.count
    congr 2
    change (γ.measure.map (fun x : ℝ => s * x)) (Icc 0 (s * L)) = _
    have hMul : Measurable (fun x : ℝ => s * x) := measurable_id.const_mul s
    rw [Measure.map_apply hMul measurableSet_Icc]
    congr 1
    ext x
    change (0 ≤ s * x ∧ s * x ≤ s * L) ↔ (0 ≤ x ∧ x ≤ L)
    rw [mul_nonneg_iff_of_pos_left hs, mul_le_mul_iff_right₀ hs]
  change ((P : Measure Configuration).map (Configuration.dilate s hs))
    {γ : Configuration | n ≤ γ.count (Icc 0 (s * L))} ≤ _ at hn
  rw [Measure.map_apply (Configuration.measurable_dilate hs) hEvent] at hn
  simpa only [preimage_ofPred_eq, hCount] using hn

/-- Stationarity moves the usual positive interval to a centered interval. -/
theorem centeredIntervalHolcombValkoTail_of_stationary {β : ℝ} {P : PointProcess}
    (hS : IsStationary P) (hTail : RightIntervalHolcombValkoTail β P) :
    CenteredIntervalHolcombValkoTail β P := by
  intro R hR
  obtain ⟨C, hC⟩ := hTail (2*R) (by positivity)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEvent : MeasurableSet {γ : Configuration | n ≤ γ.count (Icc 0 (2*R))} :=
    measurableSet_le measurable_const (Configuration.measurable_count measurableSet_Icc)
  have hLaw := congrArg (fun μ : Measure Configuration =>
    μ {γ | n ≤ γ.count (Icc 0 (2*R))}) (hS (-R))
  rw [Measure.map_apply (Configuration.measurable_translate (-R)) hEvent] at hLaw
  have hPre : Configuration.translate (-R) ⁻¹' {γ | n ≤ γ.count (Icc 0 (2*R))} =
      {γ | n ≤ γ.count (Icc (-R) R)} := by
    ext γ
    simp only [mem_preimage, mem_ofPred_eq, Configuration.count_translate_Icc]
    rw [show -R + 2*R = R by ring]
  rw [hPre] at hLaw
  exact hLaw.trans_le hn

theorem localCountExponentialMoment_of_stationary_holcombValko {β : ℝ} (hβ : 0 < β)
    {P : PointProcess} (hS : IsStationary P) (hTail : RightIntervalHolcombValkoTail β P) :
    LocalCountExponentialMoment P :=
  localCountExponentialMoment_of_holcombValko hβ
    (centeredIntervalHolcombValkoTail_of_stationary hS hTail)

                                                                         
                                                                
theorem sineBeta_localCountExponentialMoment_of_holcombValko (β : ℝ) (hβ : 0 < β)
    (hTail : RightIntervalHolcombValkoTail β (sineBetaLaw β hβ)) :
    LocalCountExponentialMoment (sineBetaLaw β hβ) :=
  localCountExponentialMoment_of_stationary_holcombValko hβ
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ) hTail

end SineBetaTailTriviality

end
