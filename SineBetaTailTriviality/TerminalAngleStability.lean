module

public import SineBetaMom.PhaseNormalization
public import SineBetaMom.PhaseIntervalAngleCount
public import Mathlib.Data.Int.Interval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality
noncomputable section

/-- The endpoint lattice index uses the native sign: phase = angle + L*j. -/
def terminalLatticeIndex (L x θ : ℝ) : ℤ := ⌊(x - θ) / L⌋

theorem measurable_terminalLatticeIndex (L x : ℝ) : Measurable (terminalLatticeIndex L x) :=
  ((measurable_const.sub measurable_id).div_const L).floor

private theorem fract_intervalIntegrable (L x a b : ℝ) :
    IntervalIntegrable (fun θ => Int.fract ((x - θ) / L)) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
    (((measurable_const.sub measurable_id).div_const L).fract.aestronglyMeasurable) 1
  exact ae_of_all _ fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

theorem terminalLatticeIndex_intervalIntegrable (L x a b : ℝ) :
    IntervalIntegrable (fun θ => (terminalLatticeIndex L x θ : ℝ)) volume a b := by
  have he : (fun θ => (terminalLatticeIndex L x θ : ℝ)) =
      fun θ => (x - θ) / L - Int.fract ((x - θ) / L) := by
    funext θ
    simp only [terminalLatticeIndex, Int.fract]
    ring
  rw [he]
  exact ((continuous_const.sub continuous_id).div_const L).intervalIntegrable _ _ |>.sub
    (fract_intervalIntegrable L x a b)

private theorem integral_fract_phase_eq (L : ℝ) (hL : 0 < L) (a x y : ℝ) :
    (∫ θ in a..a + L, Int.fract ((x - θ) / L)) =
      ∫ θ in a..a + L, Int.fract ((y - θ) / L) := by
  let f := fun θ : ℝ => Int.fract (-θ / L)
  have hper : Function.Periodic f L := by
    intro θ
    change Int.fract (-(θ + L) / L) = Int.fract (-θ / L)
    rw [show -(θ + L) / L = -θ / L - 1 by field_simp; ring]
    exact Int.fract_sub_one _
  have he (z θ : ℝ) : Int.fract ((z - θ) / L) = f (θ - z) := by
    dsimp [f]
    congr 1
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right]
  convert hper.intervalIntegral_add_eq (a - x) (a - y) using 1 <;> congr 1 <;> ring

/-- Exact signed first moment of two endpoint lattice indices over one full angle period. -/
theorem integral_terminalLatticeIndex_sub (L : ℝ) (hL : 0 < L) (a x y : ℝ) :
    (∫ θ in a..a + L,
      ((terminalLatticeIndex L x θ : ℝ) - (terminalLatticeIndex L y θ : ℝ))) = x - y := by
  have he (θ : ℝ) :
      (terminalLatticeIndex L x θ : ℝ) - (terminalLatticeIndex L y θ : ℝ) =
        (x - y) / L - (Int.fract ((x - θ) / L) - Int.fract ((y - θ) / L)) := by
    simp only [terminalLatticeIndex, Int.fract]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    ((fract_intervalIntegrable L x a (a + L)).sub (fract_intervalIntegrable L y a (a + L))),
    intervalIntegral.integral_sub (fract_intervalIntegrable L x a (a + L))
      (fract_intervalIntegrable L y a (a + L)), integral_fract_phase_eq L hL a x y,
    sub_self, sub_zero, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, smul_eq_mul]
  field_simp

/-- Exact expected absolute rounding error before normalizing angle Lebesgue measure. -/
theorem integral_abs_terminalLatticeIndex_sub (L : ℝ) (hL : 0 < L) (a x y : ℝ) :
    (∫ θ in a..a + L,
      |(terminalLatticeIndex L x θ : ℝ) - (terminalLatticeIndex L y θ : ℝ)|) = |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hm (θ : ℝ) : (terminalLatticeIndex L x θ : ℝ) ≤ terminalLatticeIndex L y θ := by
      exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy θ) hL.le)
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (hm _)), neg_sub]
    rw [integral_terminalLatticeIndex_sub L hL a y x, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · have hm (θ : ℝ) : (terminalLatticeIndex L y θ : ℝ) ≤ terminalLatticeIndex L x θ := by
      exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hyx θ) hL.le)
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hm _))]
    rw [integral_terminalLatticeIndex_sub L hL a x y, abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- One full-period uniform angle law; arbitrary origins include both native and centered angles. -/
def uniformTerminalAngle (a L : ℝ) : Measure ℝ :=
  ENNReal.ofReal L⁻¹ • volume.restrict (Ioc a (a + L))

theorem uniformTerminalAngle_probability (a : ℝ) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformTerminalAngle a L) := by
  constructor
  simp only [uniformTerminalAngle, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, add_sub_cancel_left]
  change ENNReal.ofReal L⁻¹ * ENNReal.ofReal L = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

/-- The expected absolute lattice-index error is exactly phase distance divided by the period. -/
theorem integral_abs_terminalLatticeIndex_sub_uniform (a : ℝ) {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    (∫ θ, |(terminalLatticeIndex L x θ : ℝ) - (terminalLatticeIndex L y θ : ℝ)|
      ∂uniformTerminalAngle a L) = |x - y| / L := by
  rw [uniformTerminalAngle, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le)]
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + L),
    integral_abs_terminalLatticeIndex_sub L hL a x y]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Quantitative stability of endpoint rounding under an independent uniform angle. -/
theorem uniformTerminalAngle_rounding_mismatch_le (a : ℝ) {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    uniformTerminalAngle a L {θ | terminalLatticeIndex L x θ ≠ terminalLatticeIndex L y θ} ≤
      ENNReal.ofReal (|x - y| / L) := by
  have hInt : Integrable (fun θ => |(terminalLatticeIndex L x θ : ℝ) -
      (terminalLatticeIndex L y θ : ℝ)|) (uniformTerminalAngle a L) := by
    apply Integrable.smul_measure
    exact ((terminalLatticeIndex_intervalIntegrable L x a (a + L)).sub
      (terminalLatticeIndex_intervalIntegrable L y a (a + L))).abs.1
    exact ENNReal.ofReal_ne_top
  rw [← integral_abs_terminalLatticeIndex_sub_uniform a hL x y]
  apply hInt.measure_le_integral (ae_of_all _ fun _ => abs_nonneg _)
  intro θ hθ
  have hz : (1 : ℤ) ≤ |terminalLatticeIndex L x θ - terminalLatticeIndex L y θ| :=
    Int.one_le_abs (sub_ne_zero.mpr hθ)
  exact_mod_cast hz

/-- The native zero-tilt angle law is exactly the uniform full-period law. -/
theorem terminalLaw_zero_eq_uniformTerminalAngle :
    SineBetaMom.terminalLaw 0 = uniformTerminalAngle 0 (2 * Real.pi) := by
  simp [SineBetaMom.terminalLaw, uniformTerminalAngle, withDensity_const,
    restrict_Ico_eq_restrict_Ioc]

/-- Native Sineβ normalization: no centered-angle or sign convention is substituted. -/
theorem terminalLaw_zero_rounding_mismatch_le (x y : ℝ) :
    SineBetaMom.terminalLaw 0
      {θ | terminalLatticeIndex (2 * Real.pi) x θ ≠ terminalLatticeIndex (2 * Real.pi) y θ} ≤
      ENNReal.ofReal (|x - y| / (2 * Real.pi)) := by
  rw [terminalLaw_zero_eq_uniformTerminalAngle]
  exact uniformTerminalAngle_rounding_mismatch_le 0 (by positivity) x y

/-- Simultaneous endpoint-vector rounding needs no independence between coordinates. -/
theorem uniformTerminalAngle_vector_mismatch_le {ι : Type*} [Fintype ι]
    (a : ℝ) {L : ℝ} (hL : 0 < L) (x y : ι → ℝ) :
    uniformTerminalAngle a L
      {θ | (fun i => terminalLatticeIndex L (x i) θ) ≠
        (fun i => terminalLatticeIndex L (y i) θ)} ≤
      ENNReal.ofReal (∑ i, |x i - y i| / L) := by
  have hSet : {θ | (fun i => terminalLatticeIndex L (x i) θ) ≠
      (fun i => terminalLatticeIndex L (y i) θ)} =
      ⋃ i, {θ | terminalLatticeIndex L (x i) θ ≠ terminalLatticeIndex L (y i) θ} := by
    ext θ
    change (¬ (fun i => terminalLatticeIndex L (x i) θ) =
      (fun i => terminalLatticeIndex L (y i) θ)) ↔ _
    simp only [mem_iUnion, mem_ofPred_eq, funext_iff, not_forall]
  rw [hSet, ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (abs_nonneg _) hL.le)]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
    uniformTerminalAngle_rounding_mismatch_le a hL (x i) (y i))

theorem terminalLaw_zero_vector_mismatch_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    SineBetaMom.terminalLaw 0
      {θ | (fun i => terminalLatticeIndex (2 * Real.pi) (x i) θ) ≠
        (fun i => terminalLatticeIndex (2 * Real.pi) (y i) θ)} ≤
      ENNReal.ofReal (∑ i, |x i - y i| / (2 * Real.pi)) := by
  rw [terminalLaw_zero_eq_uniformTerminalAngle]
  exact uniformTerminalAngle_vector_mismatch_le 0 (by positivity) x y

/-- Every fixed endpoint avoids the terminal lattice almost surely. -/
theorem uniformTerminalAngle_ae_off_lattice (a L x : ℝ) :
    ∀ᵐ θ ∂uniformTerminalAngle a L, ∀ j : ℤ, x ≠ θ + L * (j : ℝ) := by
  have hNull : uniformTerminalAngle a L (⋃ j : ℤ, {x - L * (j : ℝ)}) = 0 := by
    apply measure_iUnion_null
    intro j
    simp [uniformTerminalAngle, Measure.smul_apply]
  rw [ae_iff]
  have he : {θ | ¬ ∀ j : ℤ, x ≠ θ + L * (j : ℝ)} =
      ⋃ j : ℤ, {x - L * (j : ℝ)} := by
    ext θ
    simp only [mem_ofPred_eq, not_forall, not_not, mem_iUnion, mem_singleton_iff]
    apply exists_congr
    intro j
    constructor <;> intro h <;> linarith
  rw [he]
  exact hNull

/-- Off the native lattice, small endpoint perturbations leave its rounded index unchanged. -/
theorem terminalLatticeIndex_eventually_eq {L x θ : ℝ} (hL : 0 < L)
    (hOff : ∀ j : ℤ, x ≠ θ + L * (j : ℝ)) :
    ∀ᶠ y in 𝓝 x, terminalLatticeIndex L y θ = terminalLatticeIndex L x θ := by
  let u := (x - θ) / L
  let k := ⌊u⌋
  have hlo : (k : ℝ) < u := by
    apply lt_of_le_of_ne (Int.floor_le u)
    intro he
    apply hOff k
    dsimp [u] at he
    have hh := (eq_div_iff hL.ne').mp he
    linarith
  have hhi : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  have hn : Ioo (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝 u := Ioo_mem_nhds hlo hhi
  have ht : Tendsto (fun y : ℝ => (y - θ) / L) (𝓝 x) (𝓝 u) :=
    ((continuous_id.sub continuous_const).div_const L).continuousAt.tendsto
  filter_upwards [ht.eventually hn] with y hy
  change ⌊(y - θ) / L⌋ = k
  exact Int.floor_eq_on_Ico k _ ⟨hy.1.le, hy.2⟩

/-- The floor discontinuity is null under the independent full-period terminal angle. -/
theorem uniformTerminalAngle_ae_rounding_continuity (a : ℝ) {L : ℝ}
    (hL : 0 < L) (x : ℝ) :
    ∀ᵐ θ ∂uniformTerminalAngle a L,
      ∀ᶠ y in 𝓝 x, terminalLatticeIndex L y θ = terminalLatticeIndex L x θ :=
  (uniformTerminalAngle_ae_off_lattice a L x).mono fun _ hθ =>
    terminalLatticeIndex_eventually_eq hL hθ

/-- Random endpoint phases under a product law; the bound is the expected phase error. -/
theorem prod_uniformTerminalAngle_rounding_mismatch_le
    (ν : Measure (ℝ × ℝ)) (a : ℝ) {L : ℝ} (hL : 0 < L) :
    (ν.prod (uniformTerminalAngle a L))
      {p | terminalLatticeIndex L p.1.1 p.2 ≠ terminalLatticeIndex L p.1.2 p.2} ≤
      ∫⁻ p, ENNReal.ofReal (|p.1 - p.2| / L) ∂ν := by
  let : IsProbabilityMeasure (uniformTerminalAngle a L) := uniformTerminalAngle_probability a hL
  have hm₁ : Measurable (fun p : (ℝ × ℝ) × ℝ => terminalLatticeIndex L p.1.1 p.2) :=
    ((measurable_fst.fst.sub measurable_snd).div_const L).floor
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × ℝ => terminalLatticeIndex L p.1.2 p.2) :=
    ((measurable_fst.snd.sub measurable_snd).div_const L).floor
  have hBad : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      terminalLatticeIndex L p.1.1 p.2 ≠ terminalLatticeIndex L p.1.2 p.2} :=
    (measurableSet_eq_fun hm₁ hm₂).compl
  rw [Measure.prod_apply hBad]
  exact lintegral_mono fun p => uniformTerminalAngle_rounding_mismatch_le a hL p.1 p.2

/-- Independence of the whole endpoint pair from the terminal angle is sufficient;
no independence between the endpoint phases is asserted or needed. -/
theorem indep_uniformTerminalAngle_rounding_mismatch_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y Θ : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hΘ : Measurable Θ)
    (a : ℝ) {L : ℝ} (hL : 0 < L)
    (hLaw : μ.map Θ = uniformTerminalAngle a L)
    (hIndep : ProbabilityTheory.IndepFun (fun ω => (X ω, Y ω)) Θ μ) :
    μ {ω | terminalLatticeIndex L (X ω) (Θ ω) ≠ terminalLatticeIndex L (Y ω) (Θ ω)} ≤
      ∫⁻ ω, ENNReal.ofReal (|X ω - Y ω| / L) ∂μ := by
  let ν := μ.map (fun ω => (X ω, Y ω))
  have hm₁ : Measurable (fun p : (ℝ × ℝ) × ℝ => terminalLatticeIndex L p.1.1 p.2) :=
    ((measurable_fst.fst.sub measurable_snd).div_const L).floor
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × ℝ => terminalLatticeIndex L p.1.2 p.2) :=
    ((measurable_fst.snd.sub measurable_snd).div_const L).floor
  have hEq := hIndep.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hΘ.aemeasurable
  rw [hLaw] at hEq
  have hBound := prod_uniformTerminalAngle_rounding_mismatch_le ν a hL
  have hBad : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      terminalLatticeIndex L p.1.1 p.2 ≠ terminalLatticeIndex L p.1.2 p.2} :=
    (measurableSet_eq_fun hm₁ hm₂).compl
  rw [← hEq, Measure.map_apply ((hX.prodMk hY).prodMk hΘ) hBad] at hBound
  have hD : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hError : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| / L)) := by
    simpa only [Real.norm_eq_abs] using (hD.norm.div_const L).ennreal_ofReal
  change μ {ω | terminalLatticeIndex L (X ω) (Θ ω) ≠ terminalLatticeIndex L (Y ω) (Θ ω)} ≤
    ∫⁻ p, ENNReal.ofReal (|p.1 - p.2| / L) ∂μ.map (fun ω => (X ω, Y ω)) at hBound
  rw [lintegral_map hError (hX.prodMk hY)] at hBound
  exact hBound

/-- Native zero-tilt formulation of the independent endpoint error bound. -/
theorem indep_terminalLaw_zero_rounding_mismatch_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y Θ : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hΘ : Measurable Θ)
    (hLaw : μ.map Θ = SineBetaMom.terminalLaw 0)
    (hIndep : ProbabilityTheory.IndepFun (fun ω => (X ω, Y ω)) Θ μ) :
    μ {ω | terminalLatticeIndex (2 * Real.pi) (X ω) (Θ ω) ≠
      terminalLatticeIndex (2 * Real.pi) (Y ω) (Θ ω)} ≤
      ∫⁻ ω, ENNReal.ofReal (|X ω - Y ω| / (2 * Real.pi)) ∂μ :=
  indep_uniformTerminalAngle_rounding_mismatch_le μ hX hY hΘ 0 (by positivity)
    (hLaw.trans terminalLaw_zero_eq_uniformTerminalAngle) hIndep

/-- Exact integer counting of the native terminal lattice in a half-open interval.
Both endpoints are exact: no off-lattice exclusion is imposed. -/
theorem terminalAngleCrossings_eq_floor (L : ℝ) (hL : 0 < L) (a b θ : ℝ) :
    (∑' j : ℤ, (Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) (θ + (j : ℝ) * L)) =
      ((terminalLatticeIndex L b θ - terminalLatticeIndex L a θ).toNat : ℝ≥0∞) := by
  let s := Finset.Ioc (terminalLatticeIndex L a θ) (terminalLatticeIndex L b θ)
  have hMem (j : ℤ) : θ + (j : ℝ) * L ∈ Ioc a b ↔ j ∈ s := by
    dsimp [s, terminalLatticeIndex]
    simp only [mem_Ioc, Finset.mem_Ioc, Int.floor_lt, Int.le_floor,
      div_lt_iff₀ hL, le_div_iff₀ hL]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    _ = ∑' j : ℤ, (s : Set ℤ).indicator (fun _ => (1 : ℝ≥0∞)) j := by
      apply tsum_congr
      intro j
      by_cases hj : j ∈ s
      · rw [indicator_of_mem hj, indicator_of_mem ((hMem j).mpr hj)]
      · rw [indicator_of_notMem hj, indicator_of_notMem (fun h => hj ((hMem j).mp h))]
    _ = ∑ j ∈ s, (1 : ℝ≥0∞) := (sum_eq_tsum_indicator (fun _ : ℤ => (1 : ℝ≥0∞)) s).symm
    _ = _ := by simp [s, Int.card_Ioc]

/-- The raw phase process realizes exact half-open interval counts by endpoint floors. -/
theorem ae_pointCount_Ioc_eq_terminalLatticeIndex
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    (hβ : 0 < β) (hδ : 0 ≤ δ) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P.law, SineBetaMom.pointCount P (Ioc a b) ω =
      ((terminalLatticeIndex (2 * Real.pi) (P.phase b 0 ω) (P.terminal ω) -
        terminalLatticeIndex (2 * Real.pi) (P.phase a 0 ω) (P.terminal ω)).toNat : ℝ≥0∞) := by
  filter_upwards [SineBetaMom.ae_pointCount_Ioc_eq_terminalAngleCount hP hβ hδ hab] with ω hω
  rw [hω]
  exact terminalAngleCrossings_eq_floor _ (by positivity) _ _ _

/-- A real representative modulo the terminal-angle period. -/
def terminalAngleMod (L θ : ℝ) : ℝ := L * Int.fract (θ / L)

theorem terminalAngleMod_mem_Ico {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    terminalAngleMod L θ ∈ Ico 0 L := by
  exact ⟨mul_nonneg hL.le (Int.fract_nonneg _),
    (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hL).trans_eq (mul_one L)⟩

theorem terminalAngleMod_eq_sub_floor {L : ℝ} (hL : L ≠ 0) (θ : ℝ) :
    terminalAngleMod L θ = θ - L * (⌊θ / L⌋ : ℝ) := by
  unfold terminalAngleMod Int.fract
  field_simp

/-- Subtracting a common phase base changes each endpoint index by the same
integer; the new angle is exactly (Θ-base) modulo L. -/
theorem terminalLatticeIndex_modAngle_shift {L : ℝ} (hL : L ≠ 0) (base x θ : ℝ) :
    terminalLatticeIndex L x θ =
      terminalLatticeIndex L (x - base) (terminalAngleMod L (θ - base)) - ⌊(θ - base) / L⌋ := by
  unfold terminalLatticeIndex
  rw [terminalAngleMod_eq_sub_floor hL]
  have he : (x - θ) / L =
      ((x - base) - ((θ - base) - L * (⌊(θ - base) / L⌋ : ℝ))) / L -
        (⌊(θ - base) / L⌋ : ℝ) := by
    field_simp
    ring
  rw [he, Int.floor_sub_intCast]

/-- The common integer offset cancels exactly in every relative interval count. -/
theorem terminalLatticeIndex_sub_modAngle_shift {L : ℝ} (hL : L ≠ 0)
    (base x y θ : ℝ) :
    terminalLatticeIndex L y θ - terminalLatticeIndex L x θ =
      terminalLatticeIndex L (y - base) (terminalAngleMod L (θ - base)) -
        terminalLatticeIndex L (x - base) (terminalAngleMod L (θ - base)) := by
  rw [terminalLatticeIndex_modAngle_shift hL base y θ,
    terminalLatticeIndex_modAngle_shift hL base x θ]
  omega

/-- The zero-length interval is included in the exact floor realization. -/
theorem ae_pointCount_Ioc_eq_terminalLatticeIndex_of_le
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    (hβ : 0 < β) (hδ : 0 ≤ δ) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ω ∂P.law, SineBetaMom.pointCount P (Ioc a b) ω =
      ((terminalLatticeIndex (2 * Real.pi) (P.phase b 0 ω) (P.terminal ω) -
        terminalLatticeIndex (2 * Real.pi) (P.phase a 0 ω) (P.terminal ω)).toNat : ℝ≥0∞) := by
  rcases hab.eq_or_lt with rfl | h
  · exact ae_of_all _ fun _ => by simp [SineBetaMom.pointCount]
  · exact ae_pointCount_Ioc_eq_terminalLatticeIndex hP hβ hδ h

/-- All finite (indeed countable) endpoint families can be realized on one full event. -/
theorem ae_pointCount_Ioc_vector_eq_terminalLatticeIndex
    {ι : Type*} [Countable ι] {P : SineBetaMom.PhaseModel} {β δ : ℝ}
    (hP : SineBetaMom.IsPhaseModel P β δ) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) :
    ∀ᵐ ω ∂P.law, ∀ i, SineBetaMom.pointCount P (Ioc (a i) (b i)) ω =
      ((terminalLatticeIndex (2 * Real.pi) (P.phase (b i) 0 ω) (P.terminal ω) -
        terminalLatticeIndex (2 * Real.pi) (P.phase (a i) 0 ω) (P.terminal ω)).toNat : ℝ≥0∞) :=
  ae_all_iff.mpr fun i => ae_pointCount_Ioc_eq_terminalLatticeIndex_of_le hP hβ hδ (hab i)

/-- The exact raw count formula after subtracting any common random phase base.
No exceptional-angle restriction is needed for the integer-offset cancellation. -/
theorem ae_pointCount_Ioc_eq_relativeTerminalLatticeIndex
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    (hβ : 0 < β) (hδ : 0 ≤ δ) {a b : ℝ} (hab : a ≤ b) (base : P.Sample → ℝ) :
    ∀ᵐ ω ∂P.law, SineBetaMom.pointCount P (Ioc a b) ω =
      ((terminalLatticeIndex (2 * Real.pi) (P.phase b 0 ω - base ω)
          (terminalAngleMod (2 * Real.pi) (P.terminal ω - base ω)) -
        terminalLatticeIndex (2 * Real.pi) (P.phase a 0 ω - base ω)
          (terminalAngleMod (2 * Real.pi) (P.terminal ω - base ω))).toNat : ℝ≥0∞) := by
  filter_upwards [ae_pointCount_Ioc_eq_terminalLatticeIndex_of_le hP hβ hδ hab] with ω hω
  rw [hω, terminalLatticeIndex_sub_modAngle_shift (by positivity) (base ω)]

/-- Joint endpoint/angle continuity away from the same exact lattice. -/
theorem continuousAt_terminalLatticeIndex {L x θ : ℝ} (hL : 0 < L)
    (hOff : ∀ j : ℤ, x ≠ θ + L * (j : ℝ)) :
    ContinuousAt (fun p : ℝ × ℝ => terminalLatticeIndex L p.1 p.2) (x, θ) := by
  let u := (x - θ) / L
  let k := ⌊u⌋
  have hlo : (k : ℝ) < u := by
    apply lt_of_le_of_ne (Int.floor_le u)
    intro he
    apply hOff k
    dsimp [u] at he
    have hh := (eq_div_iff hL.ne').mp he
    linarith
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1 - p.2) / L) (𝓝 (x, θ)) (𝓝 u) :=
    ((continuous_fst.sub continuous_snd).div_const L).continuousAt.tendsto
  have he : (fun p : ℝ × ℝ => terminalLatticeIndex L p.1 p.2) =ᶠ[𝓝 (x, θ)] fun _ => k := by
    filter_upwards [ht.eventually (Ioo_mem_nhds hlo (Int.lt_floor_add_one u))] with p hp
    exact Int.floor_eq_on_Ico k _ ⟨hp.1.le, hp.2⟩
  exact continuousAt_const.congr_of_eventuallyEq he

theorem measurable_terminalAngleMod (L : ℝ) : Measurable (terminalAngleMod L) :=
  (measurable_id.div_const L).fract.const_mul L

theorem terminalAngleMod_periodic {L : ℝ} (hL : L ≠ 0) :
    Function.Periodic (terminalAngleMod L) L := by
  intro θ
  unfold terminalAngleMod
  rw [show (θ + L) / L = θ / L + 1 by field_simp, Int.fract_add_one]

theorem terminalAngleMod_eq_self {L θ : ℝ} (hL : 0 < L) (hθ : θ ∈ Ico 0 L) :
    terminalAngleMod L θ = θ := by
  unfold terminalAngleMod
  rw [Int.fract_eq_self.mpr ⟨div_nonneg hθ.1 hL.le, (div_lt_one hL).mpr hθ.2⟩]
  exact mul_div_cancel₀ θ hL.ne'

/-- Rotating an independent full-period angle and taking its real modulo
representative preserves integrals, for any choice of the original angle origin. -/
theorem integral_terminalAngleMod_sub_uniform (a base : ℝ) {L : ℝ} (hL : 0 < L)
    (f : ℝ → ℝ) :
    (∫ θ, f (terminalAngleMod L (θ - base)) ∂uniformTerminalAngle a L) =
      ∫ θ, f θ ∂uniformTerminalAngle 0 L := by
  rw [uniformTerminalAngle, uniformTerminalAngle, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + L),
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 0 + L)]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => f (terminalAngleMod L θ)) base]
  have hper : Function.Periodic (fun θ => f (terminalAngleMod L θ)) L :=
    (terminalAngleMod_periodic hL.ne').comp f
  have hShift := hper.intervalIntegral_add_eq (a - base) 0
  rw [show a + L - base = a - base + L by ring, hShift]
  apply intervalIntegral.integral_congr_ae
  have hNot : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ L := by simp [ae_iff]
  filter_upwards [hNot] with θ hθ
  intro hθI
  have ht : θ ∈ Ioc 0 L := by
    simpa only [zero_add, uIoc_of_le hL.le] using hθI
  have hI : θ ∈ Ico 0 L := ⟨ht.1.le, lt_of_le_of_ne ht.2 hθ⟩
  rw [terminalAngleMod_eq_self hL hI]

/-- Uniformity survives the modulo shift required by the relative-phase count formula. -/
theorem uniformTerminalAngle_map_mod_sub (a base : ℝ) {L : ℝ} (hL : 0 < L) :
    (uniformTerminalAngle a L).map (fun θ => terminalAngleMod L (θ - base)) =
      uniformTerminalAngle 0 L := by
  let : IsProbabilityMeasure (uniformTerminalAngle a L) := uniformTerminalAngle_probability a hL
  let : IsProbabilityMeasure (uniformTerminalAngle 0 L) := uniformTerminalAngle_probability 0 hL
  have hm : Measurable (fun θ => terminalAngleMod L (θ - base)) :=
    (measurable_terminalAngleMod L).comp (measurable_id.sub_const base)
  ext B hB
  rw [Measure.map_apply hm hB]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (uniformTerminalAngle a L).real ((fun θ => terminalAngleMod L (θ - base)) ⁻¹' B) =
    (uniformTerminalAngle 0 L).real B
  rw [← integral_indicator_one (hm hB), ← integral_indicator_one hB]
  convert integral_terminalAngleMod_sub_uniform a base hL (B.indicator (fun _ => (1 : ℝ))) using 1
  apply integral_congr_ae
  exact ae_of_all _ fun θ =>
    (Set.indicator_comp_right (fun θ => terminalAngleMod L (θ - base))
      (s := B) (g := fun _ => (1 : ℝ)) (x := θ)).symm

end
end SineBetaTailTriviality
end
