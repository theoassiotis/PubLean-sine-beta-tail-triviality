module

public import SineBetaDLR.DilationCumulative
public import SineBetaDLR.ConfigurationLaws
public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.StructuralStatements
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The centered particle count in the nonnegative box, zero in the empty box. -/
def boxCountDiscrepancy (L : ℝ) (γ : Configuration) : ℝ :=
  (γ.count (box L) : ℝ) - max L 0

/-- The count tied down to vanish at both ends of the box. -/
def bridgeCountDiscrepancy (L s : ℝ) (γ : Configuration) : ℝ :=
  boxCountDiscrepancy s γ - (s / L) * boxCountDiscrepancy L γ

def boxCountDiscrepancySecondMoment (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal ((boxCountDiscrepancy L γ) ^ 2) ∂(P : Measure Configuration)

def bridgeCountDiscrepancySecondMoment (P : PointProcess) (L s : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal ((bridgeCountDiscrepancy L s γ) ^ 2) ∂(P : Measure Configuration)

theorem measurable_boxCountDiscrepancy (L : ℝ) : Measurable (boxCountDiscrepancy L) :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count (measurableSet_box L))).sub_const _

theorem measurable_bridgeCountDiscrepancy (L s : ℝ) :
    Measurable (bridgeCountDiscrepancy L s) :=
  (measurable_boxCountDiscrepancy s).sub ((measurable_boxCountDiscrepancy L).const_mul _)

@[simp] theorem boxCountDiscrepancy_zero (γ : Configuration) : boxCountDiscrepancy 0 γ = 0 := by
  simp [boxCountDiscrepancy, Configuration.count, box_zero]

theorem boxCountDiscrepancy_of_pos {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    boxCountDiscrepancy L γ = (γ.count (Icc 0 L) : ℝ) - L := by
  simp [boxCountDiscrepancy, box_of_pos hL, max_eq_left hL.le]

theorem boxCountDiscrepancySecondMoment_of_pos (P : PointProcess) {L : ℝ} (hL : 0 < L) :
    boxCountDiscrepancySecondMoment P L = countDiscrepancySecondMoment P 0 L := by
  simp only [boxCountDiscrepancySecondMoment, boxCountDiscrepancy_of_pos hL,
    countDiscrepancySecondMoment, sub_zero]

/-- Unit intensity excludes a particle at each fixed deterministic location. -/
theorem ae_measure_singleton_eq_zero {P : PointProcess} (hP : UnitIntensity P) (x : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ.measure {x} = 0 := by
  apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton x))).mp
  simpa using hP {x} (measurableSet_singleton x) Bornology.isBounded_singleton

theorem Configuration.count_translate_Icc (γ : Configuration) (a t : ℝ) :
    (γ.translate a).count (Icc 0 t) = γ.count (Icc a (a + t)) := by
  unfold Configuration.count
  congr 2
  change (γ.measure.map (fun x : ℝ => x - a)) (Icc 0 t) = _
  have hf : Measurable (fun x : ℝ => x - a) := measurable_id.sub_const a
  rw [Measure.map_apply hf measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Stationarity identifies all translated closed-interval discrepancy moments. -/
theorem countDiscrepancySecondMoment_translate {P : PointProcess} (hP : IsStationary P)
    (a t : ℝ) :
    countDiscrepancySecondMoment P a (a + t) = countDiscrepancySecondMoment P 0 t := by
  let f : Configuration → ℝ≥0∞ := fun γ =>
    ENNReal.ofReal (((γ.count (Icc 0 t) : ℝ)-t)^2)
  have hf : Measurable f := by
    exact ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const t).pow_const 2).ennreal_ofReal
  calc
    countDiscrepancySecondMoment P a (a + t) =
        ∫⁻ γ, f (γ.translate a) ∂(P : Measure Configuration) := by
      simp only [countDiscrepancySecondMoment, f, Configuration.count_translate_Icc,
        add_sub_cancel_left]
    _ = ∫⁻ γ, f γ ∂((P : Measure Configuration).map (Configuration.translate a)) :=
      (lintegral_map hf (Configuration.measurable_translate a)).symm
    _ = countDiscrepancySecondMoment P 0 t := by
      rw [hP a]
      simp only [countDiscrepancySecondMoment, f, sub_zero]

/-- The discrepancy in the right half-open remainder of a split interval. -/
def rightCountDiscrepancy (s L : ℝ) (γ : Configuration) : ℝ :=
  (γ.count (Ioc s L) : ℝ) - (L - s)

theorem measurable_rightCountDiscrepancy (s L : ℝ) :
    Measurable (rightCountDiscrepancy s L) :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count measurableSet_Ioc)).sub_const _

theorem boxCountDiscrepancy_split {s L : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (γ : Configuration) :
    boxCountDiscrepancy L γ = boxCountDiscrepancy s γ + rightCountDiscrepancy s L γ := by
  have hL : 0 < L := hs.trans_le hsL
  have hm : γ.measure (Icc 0 L) = γ.measure (Icc 0 s) + γ.measure (Ioc s L) := by
    rw [← Icc_union_Ioc_eq_Icc hs.le hsL, measure_union]
    · exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2) hy.1)
    · exact measurableSet_Ioc
  rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
    γ.measure_eq_count measurableSet_Ioc ((Metric.isBounded_Icc _ _).subset Ioc_subset_Icc_self)] at hm
  have hn : γ.count (Icc 0 L) = γ.count (Icc 0 s) + γ.count (Ioc s L) := by
    exact_mod_cast hm
  rw [boxCountDiscrepancy_of_pos hL, boxCountDiscrepancy_of_pos hs, hn, Nat.cast_add,
    rightCountDiscrepancy]
  ring

/-- Endpoint-nullness converts the right count to a translated count. -/
theorem rightCountDiscrepancy_secondMoment {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (s L : ℝ) :
    (∫⁻ γ, ENNReal.ofReal ((rightCountDiscrepancy s L γ)^2) ∂(P : Measure Configuration)) =
      countDiscrepancySecondMoment P 0 (L - s) := by
  calc
    _ = countDiscrepancySecondMoment P s L := by
      apply lintegral_congr_ae
      filter_upwards [ae_measure_singleton_eq_zero hI s] with γ hγ
      have hm : γ.measure (Ioc s L) = γ.measure (Icc s L) :=
        measure_congr (Ioc_ae_eq_Icc' hγ)
      simp only [rightCountDiscrepancy]
      unfold Configuration.count
      rw [hm]
    _ = _ := by
      convert countDiscrepancySecondMoment_translate hP s (L - s) using 1
      congr 1
      ring

/-- The split-count bound before using the linear variance estimate. -/
theorem bridgeCountDiscrepancySecondMoment_le_split {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {s L : ℝ}
    (hs : 0 < s) (hsL : s < L) :
    bridgeCountDiscrepancySecondMoment P L s ≤
      ENNReal.ofReal (2 * (1 - s / L)^2) * countDiscrepancySecondMoment P 0 s +
      ENNReal.ofReal (2 * (s / L)^2) * countDiscrepancySecondMoment P 0 (L - s) := by
  let c := 2 * (1 - s / L)^2
  let d := 2 * (s / L)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf : Measurable (fun γ => ENNReal.ofReal ((boxCountDiscrepancy s γ)^2)) :=
    ((measurable_boxCountDiscrepancy s).pow_const 2).ennreal_ofReal
  have hg : Measurable (fun γ => ENNReal.ofReal ((rightCountDiscrepancy s L γ)^2)) :=
    ((measurable_rightCountDiscrepancy s L).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ γ, ENNReal.ofReal c * ENNReal.ofReal ((boxCountDiscrepancy s γ)^2) +
        ENNReal.ofReal d * ENNReal.ofReal ((rightCountDiscrepancy s L γ)^2)
        ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      have hb := boxCountDiscrepancy_split hs hsL.le γ
      have hsq : (bridgeCountDiscrepancy L s γ)^2 ≤
          c * (boxCountDiscrepancy s γ)^2 + d * (rightCountDiscrepancy s L γ)^2 := by
        dsimp [bridgeCountDiscrepancy, c, d]
        rw [hb]
        nlinarith [sq_nonneg ((1 - s / L)*boxCountDiscrepancy s γ +
          (s / L)*rightCountDiscrepancy s L γ)]
      calc
        _ ≤ ENNReal.ofReal (c * (boxCountDiscrepancy s γ)^2 +
            d * (rightCountDiscrepancy s L γ)^2) := ENNReal.ofReal_le_ofReal hsq
        _ ≤ ENNReal.ofReal (c * (boxCountDiscrepancy s γ)^2) +
            ENNReal.ofReal (d * (rightCountDiscrepancy s L γ)^2) := ENNReal.ofReal_add_le
        _ = _ := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hd]
    _ = _ := by
      have hcf : Measurable (fun γ => ENNReal.ofReal c *
          ENNReal.ofReal ((boxCountDiscrepancy s γ)^2)) := measurable_const.mul hf
      rw [lintegral_add_left hcf, lintegral_const_mul _ hf,
        lintegral_const_mul _ hg, rightCountDiscrepancy_secondMoment hP hI,
        ← boxCountDiscrepancySecondMoment, boxCountDiscrepancySecondMoment_of_pos P hs]

@[simp] theorem bridgeCountDiscrepancySecondMoment_zero (P : PointProcess) (L : ℝ) :
    bridgeCountDiscrepancySecondMoment P L 0 = 0 := by
  simp [bridgeCountDiscrepancySecondMoment, bridgeCountDiscrepancy]

@[simp] theorem bridgeCountDiscrepancySecondMoment_self (P : PointProcess)
    {L : ℝ} (hL : L ≠ 0) : bridgeCountDiscrepancySecondMoment P L L = 0 := by
  simp [bridgeCountDiscrepancySecondMoment, bridgeCountDiscrepancy, div_self hL]

/-- Equation (22), retaining the constant supplied by the linear discrepancy
bound. -/
theorem bridgeCountDiscrepancySecondMoment_le_linear_bound {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsL : s ≤ L) :
    bridgeCountDiscrepancySecondMoment P L s ≤
      ENNReal.ofReal (2 * C * s*(L - s)/L) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le hsL with rfl | hsL
  · simp [bridgeCountDiscrepancySecondMoment_self P hL.ne']
  calc
    _ ≤ ENNReal.ofReal (2 * (1 - s / L)^2) * countDiscrepancySecondMoment P 0 s +
        ENNReal.ofReal (2 * (s / L)^2) * countDiscrepancySecondMoment P 0 (L - s) :=
      bridgeCountDiscrepancySecondMoment_le_split hP hI hs hsL
    _ ≤ ENNReal.ofReal (2 * (1 - s / L)^2) * ENNReal.ofReal (C * s) +
        ENNReal.ofReal (2 * (s / L)^2) * ENNReal.ofReal (C*(L - s)) := by
      gcongr
      · exact hV s hs.le
      · exact hV (L - s) (sub_nonneg.mpr hsL.le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 - s / L)^2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (s / L)^2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring

/-- The linear bridge estimate of Lemma 3.2 follows from the explicit
stationarity, intensity, and discrepancy premises. -/
theorem bridgeCountDiscrepancySecondMoment_linear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L s : ℝ, 0 < L → 0 ≤ s → s ≤ L →
      bridgeCountDiscrepancySecondMoment P L s ≤ ENNReal.ofReal (2 * C * s*(L - s)/L) := by
  obtain ⟨C, hC, hV⟩ := hV
  refine ⟨C, hC, ?_⟩
  intro L s hL hs hsL
  apply bridgeCountDiscrepancySecondMoment_le_linear_bound hP hI hC
    (fun t ht => ?_) hL hs hsL
  simpa only [sub_zero] using hV 0 t ht

private theorem countDiscrepancySecondMoment_scaled_div_tendsto_zero
    {P : PointProcess} (hV : SublinearCountDiscrepancy P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => countDiscrepancySecondMoment P 0 (L * c) / ENNReal.ofReal L)
      atTop (𝓝 0) := by
  have ht := hV.comp (tendsto_id.atTop_mul_const hc)
  have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) ht
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change ENNReal.ofReal c * (countDiscrepancySecondMoment P 0 (L * c) /
    ENNReal.ofReal (L * c)) = countDiscrepancySecondMoment P 0 (L * c) / ENNReal.ofReal L
  apply (ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top).mpr
  calc
    ENNReal.ofReal L * (ENNReal.ofReal c *
        (countDiscrepancySecondMoment P 0 (L * c) / ENNReal.ofReal (L * c))) =
        ENNReal.ofReal (L * c) *
          (countDiscrepancySecondMoment P 0 (L * c) / ENNReal.ofReal (L * c)) := by
      rw [ENNReal.ofReal_mul hL.le]
      ac_rfl
    _ = _ := ENNReal.mul_div_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hL hc)) ENNReal.ofReal_ne_top

/-- Equation (23): the bridge variance is sublinear in the box length at each
fixed interior fraction. -/
theorem bridgeCountDiscrepancySecondMoment_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : SublinearCountDiscrepancy P)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun L : ℝ => bridgeCountDiscrepancySecondMoment P L (L * x) /
      ENNReal.ofReal L) atTop (𝓝 0) := by
  have ht1 := countDiscrepancySecondMoment_scaled_div_tendsto_zero hV hx
  have ht2 := countDiscrepancySecondMoment_scaled_div_tendsto_zero hV (sub_pos.mpr hx1)
  have hu := (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) ht1
    (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) ht2 (Or.inr (by norm_num)))
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun L => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hs : 0 < L * x := mul_pos hL hx
  have hsL : L * x < L := by nlinarith
  have hsplit := bridgeCountDiscrepancySecondMoment_le_split hP hI hs hsL
  have hr : L * x/L = x := by field_simp
  rw [hr, show L - L * x = L * (1 - x) by ring] at hsplit
  have hc1 : ENNReal.ofReal (2 * (1 - x)^2) ≤ (2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg x]
  have hc2 : ENNReal.ofReal (2 * x^2) ≤ (2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1.le)]
  calc
    _ ≤ (ENNReal.ofReal (2 * (1 - x)^2) * countDiscrepancySecondMoment P 0 (L * x) +
        ENNReal.ofReal (2 * x^2) * countDiscrepancySecondMoment P 0 (L * (1 - x))) /
        ENNReal.ofReal L := ENNReal.div_le_div_right hsplit _
    _ ≤ ((2 : ℝ≥0∞) * countDiscrepancySecondMoment P 0 (L * x) +
        2 * countDiscrepancySecondMoment P 0 (L * (1 - x))) / ENNReal.ofReal L := by
      gcongr
    _ = _ := by rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]

/-- The ordinary real-valued form of equation (22). -/
theorem bridgeCountDiscrepancySecondMoment_toReal_le_linear_bound {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsL : s ≤ L) :
    0 ≤ (bridgeCountDiscrepancySecondMoment P L s).toReal ∧
      (bridgeCountDiscrepancySecondMoment P L s).toReal ≤ 2 * C * s*(L - s)/L := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (bridgeCountDiscrepancySecondMoment_le_linear_bound hP hI hC hV hL hs hsL)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * C * s*(L - s)/L)] using he

/-- The ordinary real-valued form of equation (23). -/
theorem bridgeCountDiscrepancySecondMoment_toReal_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : SublinearCountDiscrepancy P)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun L : ℝ => (bridgeCountDiscrepancySecondMoment P L (L * x)).toReal / L)
      atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (bridgeCountDiscrepancySecondMoment_sublinear hP hI hV hx hx1)
  simp only [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change (bridgeCountDiscrepancySecondMoment P L (L * x) / ENNReal.ofReal L).toReal =
    (bridgeCountDiscrepancySecondMoment P L (L * x)).toReal / L
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hL.le]

/-- Cauchy--Schwarz for absolute products of real random variables. -/
theorem lintegral_abs_mul_le_rpow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal |f x * g x| ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  let F : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal |f x|
  let G : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal |g x|
  have hF : Measurable F := by simpa only [F, Real.norm_eq_abs] using hf.norm.ennreal_ofReal
  have hG : Measurable G := by simpa only [G, Real.norm_eq_abs] using hg.norm.ennreal_ofReal
  have hF2 (x : Ω) : (F x) ^ (2 : ℝ) = ENNReal.ofReal ((f x) ^ 2) := by
    dsimp [F]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hG2 (x : Ω) : (G x) ^ (2 : ℝ) = ENNReal.ofReal ((g x) ^ 2) := by
    dsimp [G]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  simp_rw [hF2, hG2] at he
  convert he using 1
  · apply lintegral_congr
    intro x
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    rfl

/-- Cauchy--Schwarz for the box and bridge discrepancies. -/
theorem lintegral_abs_box_bridge_le (P : PointProcess) (L s : ℝ) :
    (∫⁻ γ, ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ|
      ∂(P : Measure Configuration)) ≤
      (boxCountDiscrepancySecondMoment P L) ^ (1 / 2 : ℝ) *
        (bridgeCountDiscrepancySecondMoment P L s) ^ (1 / 2 : ℝ) :=
  lintegral_abs_mul_le_rpow (P : Measure Configuration)
    (measurable_boxCountDiscrepancy L) (measurable_bridgeCountDiscrepancy L s)

/-- The logarithmic derivative has an integrable absolute value with a scale
independent normalized integral. -/
theorem integral_abs_log_ratio {L : ℝ} (hL : 0 < L) :
    (∫ s in box L, |Real.log ((L - s)/s)|) = 2 * L * Real.log 2 := by
  have hh : 0 ≤ L / 2 := by positivity
  have hhL : L / 2 ≤ L := by linarith
  have hi := intervalIntegrable_log_ratio hL
  have hi1 : IntervalIntegrable (fun s : ℝ => Real.log ((L - s)/s)) volume 0 (L / 2) :=
    hi.mono_set (by
      rw [uIcc_of_le hh, uIcc_of_le hL.le]
      exact Icc_subset_Icc le_rfl hhL)
  have hi2 : IntervalIntegrable (fun s : ℝ => Real.log ((L - s)/s)) volume (L / 2) L :=
    hi.mono_set (by
      rw [uIcc_of_le hhL, uIcc_of_le hL.le]
      exact Icc_subset_Icc hh le_rfl)
  rw [box_of_pos hL, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le,
    ← intervalIntegral.integral_add_adjacent_intervals hi1.abs hi2.abs]
  have he1 : (∫ s in (0 : ℝ)..L / 2, |Real.log ((L - s)/s)|) =
      ∫ s in (0 : ℝ)..L / 2, Real.log ((L - s)/s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hh
    intro s hs
    change |Real.log ((L - s)/s)| = Real.log ((L - s)/s)
    apply abs_of_nonneg
    apply Real.log_nonneg
    apply (le_div_iff₀ hs.1).mpr
    linarith [hs.2]
  have he2 : (∫ s in L / 2..L, |Real.log ((L - s)/s)|) =
      -(∫ s in L / 2..L, Real.log ((L - s)/s)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le hhL
    intro s hs
    change |Real.log ((L - s)/s)| = -Real.log ((L - s)/s)
    apply abs_of_nonpos
    apply Real.log_nonpos
    · exact div_nonneg (sub_nonneg.mpr hs.2.le) (hh.trans hs.1.le)
    · apply (div_le_one (hh.trans_lt hs.1)).mpr
      linarith [hs.1]
  rw [he1, he2]
  have htotal := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have ht := integral_log_ratio hL hh hhL
  have hz := integral_log_ratio hL (x := 0) le_rfl hL.le
  rw [intervalPotential_eq hL, intervalPotential_eq hL] at ht hz
  simp only [sub_self, Real.log_zero, mul_zero, sub_zero] at ht hz
  rw [show L-L / 2 = L / 2 by ring, Real.log_div hL.ne' (by norm_num : (2 : ℝ) ≠ 0)] at ht
  nlinarith

theorem lintegral_abs_log_ratio_le {L : ℝ} (hL : 0 < L) :
    (∫⁻ s in box L, ENNReal.ofReal |Real.log ((L - s)/s)|) ≤ ENNReal.ofReal (2 * L) := by
  have hi := (integrableOn_log_ratio hL).norm
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun s => norm_nonneg (Real.log ((L - s)/s))))
  simp only [Real.norm_eq_abs] at he
  rw [← he, integral_abs_log_ratio hL]
  apply ENNReal.ofReal_le_ofReal
  have ht : Real.log 2 ≤ 1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  nlinarith

private def localBoxDiscrepancy (L : ℝ) (p : Configuration × ℝ) : ℝ :=
  if 0 < p.2 then (p.1.measure.restrict (box L) (Icc 0 p.2)).toReal - p.2 else 0

private theorem measurable_localBoxDiscrepancy (L : ℝ) : Measurable (localBoxDiscrepancy L) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_restricted_Icc (box L) (measurableSet_box L) (isBounded_box L) 0).ennreal_toReal.sub
      measurable_snd) measurable_const

private theorem localBoxDiscrepancy_eq {L : ℝ} (hL : 0 < L) (γ : Configuration)
    {s : ℝ} (hs : s ∈ box L) : localBoxDiscrepancy L (γ,s) = boxCountDiscrepancy s γ := by
  have hs' : s ∈ Icc 0 L := by simpa only [box_of_pos hL] using hs
  by_cases hs0 : 0 < s
  · dsimp [localBoxDiscrepancy]
    rw [ite_eq_left hs0, boxCountDiscrepancy_of_pos hs0,
      Measure.restrict_eq_self γ.measure (show Icc 0 s ⊆ box L by
        rw [box_of_pos hL]
        exact Icc_subset_Icc le_rfl hs'.2),
      γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp
  · have hz : s = 0 := le_antisymm (not_lt.mp hs0) hs'.1
    simp [localBoxDiscrepancy, hz]

private def localBridgeDiscrepancy (L : ℝ) (p : Configuration × ℝ) : ℝ :=
  localBoxDiscrepancy L p - (p.2/L) * boxCountDiscrepancy L p.1

private theorem measurable_localBridgeDiscrepancy (L : ℝ) :
    Measurable (localBridgeDiscrepancy L) :=
  (measurable_localBoxDiscrepancy L).sub
    ((measurable_snd.div_const L).mul ((measurable_boxCountDiscrepancy L).comp measurable_fst))

private theorem localBridgeDiscrepancy_eq {L : ℝ} (hL : 0 < L) (γ : Configuration)
    {s : ℝ} (hs : s ∈ box L) :
    localBridgeDiscrepancy L (γ,s) = bridgeCountDiscrepancy L s γ := by
  simp only [localBridgeDiscrepancy, localBoxDiscrepancy_eq hL γ hs,
    bridgeCountDiscrepancy]

/-- Tonelli's theorem for the absolute bridge integrand. -/
theorem lintegral_box_bridge_swap (P : PointProcess) {L : ℝ} (hL : 0 < L) :
    (∫⁻ γ, (∫⁻ s in box L,
      ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
        ENNReal.ofReal |Real.log ((L - s)/s)|) ∂(P : Measure Configuration)) =
    ∫⁻ s in box L, ∫⁻ γ,
      ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
        ENNReal.ofReal |Real.log ((L - s)/s)| ∂(P : Measure Configuration) := by
  let F : Configuration × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |boxCountDiscrepancy L p.1 * localBridgeDiscrepancy L p| *
      ENNReal.ofReal |Real.log ((L - p.2)/p.2)|
  have hF : Measurable F := by
    have h1 : Measurable (fun p : Configuration × ℝ =>
        ENNReal.ofReal |boxCountDiscrepancy L p.1 * localBridgeDiscrepancy L p|) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply] using
        (((measurable_boxCountDiscrepancy L).comp measurable_fst).mul
          (measurable_localBridgeDiscrepancy L)).norm.ennreal_ofReal
    have h2 : Measurable (fun p : Configuration × ℝ =>
        ENNReal.ofReal |Real.log ((L - p.2)/p.2)|) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply] using
        (Real.measurable_log.comp ((measurable_const.sub measurable_snd).div measurable_snd)).norm.ennreal_ofReal
    exact h1.mul h2
  have he (γ : Configuration) (s : ℝ) (hs : s ∈ box L) :
      F (γ,s) = ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
        ENNReal.ofReal |Real.log ((L - s)/s)| := by
    simp only [F, localBridgeDiscrepancy_eq hL γ hs]
  calc
    _ = ∫⁻ γ, (∫⁻ s in box L, F (γ,s)) ∂(P : Measure Configuration) := by
      apply lintegral_congr
      intro γ
      apply setLIntegral_congr_fun (measurableSet_box L)
      intro s hs
      exact (he γ s hs).symm
    _ = ∫⁻ s in box L, ∫⁻ γ, F (γ,s) ∂(P : Measure Configuration) :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun (measurableSet_box L)
      intro s hs
      exact lintegral_congr (fun γ => he γ s hs)

/-- The weighted dilation statistic written in bridge coordinates. -/
def weightedBridgeStatistic (L : ℝ) (γ : Configuration) : ℝ :=
  -(boxCountDiscrepancy L γ / L) *
    (∫ s in box L, bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s))

def weightedBridgeFirstMoment (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal |weightedBridgeStatistic L γ| ∂(P : Measure Configuration)

private theorem ofReal_abs_weightedBridgeStatistic_le {L : ℝ} (hL : 0 < L)
    (γ : Configuration) :
    ENNReal.ofReal |weightedBridgeStatistic L γ| ≤ ENNReal.ofReal (1 / L) *
      (∫⁻ s in box L,
        ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
          ENNReal.ofReal |Real.log ((L - s)/s)|) := by
  have hi : ENNReal.ofReal |∫ s in box L,
      bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)| ≤
      ∫⁻ s in box L, ENNReal.ofReal |bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)| := by
    simpa only [Real.enorm_eq_ofReal_abs] using
      (enorm_integral_le_lintegral_enorm
        (fun s => bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s))
        (μ := volume.restrict (box L)))
  calc
    _ = ENNReal.ofReal (1 / L) * (ENNReal.ofReal |boxCountDiscrepancy L γ| *
        ENNReal.ofReal |∫ s in box L,
          bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)|) := by
      rw [weightedBridgeStatistic, abs_mul, abs_neg, abs_div, abs_of_pos hL,
        show |boxCountDiscrepancy L γ| / L = (1 / L) * |boxCountDiscrepancy L γ| by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (1 / L) * (ENNReal.ofReal |boxCountDiscrepancy L γ| *
        ∫⁻ s in box L, ENNReal.ofReal |bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)|) := by
      gcongr
    _ = _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      apply lintegral_congr
      intro s
      simp only [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact (mul_assoc _ _ _).symm

private theorem bridgeCountDiscrepancySecondMoment_le_uniform {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsL : s ≤ L) :
    bridgeCountDiscrepancySecondMoment P L s ≤ ENNReal.ofReal (2 * C * L) := by
  apply (bridgeCountDiscrepancySecondMoment_le_linear_bound hP hI hC hV hL hs hsL).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    2 * C * s*(L - s)/L ≤ 2 * C * L*L/L := by
      apply div_le_div_of_nonneg_right _ hL.le
      gcongr
      linarith
    _ = 2 * C * L := by field_simp

/-- The first-moment estimate underlying equation (24). The constant is uniform
in `L`; only the explicit linear discrepancy premise is used here. -/
theorem weightedBridgeFirstMoment_le {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    weightedBridgeFirstMoment P L ≤
      2 * (boxCountDiscrepancySecondMoment P L) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 * C * L)) ^ (1 / 2 : ℝ) := by
  let B : ℝ≥0∞ := (boxCountDiscrepancySecondMoment P L) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (2 * C * L)) ^ (1 / 2 : ℝ)
  have hr : Measurable (fun s : ℝ => ENNReal.ofReal |Real.log ((L - s)/s)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.sub_apply, Pi.div_apply, id_eq] using
      (Real.measurable_log.comp ((measurable_const.sub measurable_id).div measurable_id)).norm.ennreal_ofReal
  calc
    _ ≤ ∫⁻ γ, ENNReal.ofReal (1 / L) *
        (∫⁻ s in box L,
          ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
            ENNReal.ofReal |Real.log ((L - s)/s)|) ∂(P : Measure Configuration) :=
      lintegral_mono (ofReal_abs_weightedBridgeStatistic_le hL)
    _ = ENNReal.ofReal (1 / L) * (∫⁻ s in box L, ∫⁻ γ,
        ENNReal.ofReal |boxCountDiscrepancy L γ * bridgeCountDiscrepancy L s γ| *
          ENNReal.ofReal |Real.log ((L - s)/s)| ∂(P : Measure Configuration)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_box_bridge_swap P hL]
    _ ≤ ENNReal.ofReal (1 / L) * (∫⁻ s in box L,
        B * ENNReal.ofReal |Real.log ((L - s)/s)|) := by
      gcongr 1
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_box L)] with s hs
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hs' : s ∈ Icc 0 L := by simpa only [box_of_pos hL] using hs
      have hq := bridgeCountDiscrepancySecondMoment_le_uniform hP hI hC hV hL hs'.1 hs'.2
      have he := lintegral_abs_box_bridge_le P L s
      gcongr 1
      apply he.trans
      dsimp [B]
      gcongr
    _ = ENNReal.ofReal (1 / L) * (B *
        (∫⁻ s in box L, ENNReal.ofReal |Real.log ((L - s)/s)|)) := by
      rw [lintegral_const_mul _ hr]
    _ ≤ ENNReal.ofReal (1 / L) * (B * ENNReal.ofReal (2 * L)) := by
      gcongr
      exact lintegral_abs_log_ratio_le hL
    _ = _ := by
      calc
        _ = (ENNReal.ofReal (1 / L) * ENNReal.ofReal (2 * L)) * B := by ac_rfl
        _ = 2 * B := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / L),
            show (1 / L)*(2 * L) = 2 by field_simp]
          simp
        _ = _ := by dsimp [B]; ac_rfl

/-- The neutral dilation of the box restriction, with its zero-particle value
specified separately. -/
def dilatedBoxStatistic (L : ℝ) (hL : 0 < L) (γ : Configuration) : ℝ :=
  let n := γ.count (box L)
  if hn : 0 < n then
    dilationStatistic n ((γ.restrict (box L) (measurableSet_box L)).dilate
      ((n : ℝ)/L) (div_pos (Nat.cast_pos.mpr hn) hL))
  else 0

/-- The random variable in equation (24); the quotient is zero at count zero. -/
def weightedDilationStatistic (L : ℝ) (hL : 0 < L) (γ : Configuration) : ℝ :=
  (boxCountDiscrepancy L γ / (γ.count (box L) : ℝ)) * dilatedBoxStatistic L hL γ

private theorem integral_bridge_eq_restricted_cumulative {L : ℝ} (hL : 0 < L)
    (γ : Configuration) :
    (∫ s in box L, bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)) =
    ∫ s in box L,
      (((γ.restrict (box L) (measurableSet_box L)).measure (Icc 0 s)).toReal -
        s / L * γ.count (box L)) * Real.log ((L - s)/s) := by
  apply setIntegral_congr_ae (measurableSet_box L)
  filter_upwards [volume.ae_ne (0 : ℝ)] with s hs0 hs
  have hs' : s ∈ Icc 0 L := by simpa only [box_of_pos hL] using hs
  have hspos : 0 < s := lt_of_le_of_ne hs'.1 (Ne.symm hs0)
  have hsub : Icc 0 s ⊆ box L := by
    rw [box_of_pos hL]
    exact Icc_subset_Icc le_rfl hs'.2
  have hm : (γ.restrict (box L) (measurableSet_box L)).measure (Icc 0 s) =
      γ.measure (Icc 0 s) := Measure.restrict_eq_self γ.measure hsub
  rw [hm, γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
  simp only [ENNReal.toReal_natCast, bridgeCountDiscrepancy,
    boxCountDiscrepancy_of_pos hspos]
  rw [boxCountDiscrepancy, max_eq_left hL.le]
  congr 1
  field_simp
  ring

/-- Equation (25) with the discrepancy/count prefactor, including count zero. -/
theorem weightedDilationStatistic_eq_weightedBridgeStatistic {L : ℝ} (hL : 0 < L)
    (γ : Configuration) (hs : γ.Simple) :
    weightedDilationStatistic L hL γ = weightedBridgeStatistic L γ := by
  let n := γ.count (box L)
  let η := γ.restrict (box L) (measurableSet_box L)
  have hη : η ∈ Configuration.fibre (box L) n :=
    γ.restrict_fibre (measurableSet_box L) (isBounded_box L)
  have hηs : η.Simple := Configuration.restrict_simple hs (measurableSet_box L)
  have hb := integral_bridge_eq_restricted_cumulative hL γ
  by_cases hn : 0 < n
  · have he := dilationStatistic_dilate_eq_integral_cumulative hL hn η hη hηs
    change (boxCountDiscrepancy L γ / (n : ℝ)) *
      (if hn : 0 < n then dilationStatistic n
        (η.dilate ((n : ℝ)/L) (div_pos (Nat.cast_pos.mpr hn) hL)) else 0) = _
    rw [dite_eq_left hn, he, weightedBridgeStatistic, hb]
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    let I : ℝ := ∫ s in box L,
      ((η.measure (Icc 0 s)).toReal - s / L*(n : ℝ)) * Real.log ((L - s)/s)
    change (boxCountDiscrepancy L γ / (n : ℝ)) * (-((n : ℝ)/L) * I) =
      -(boxCountDiscrepancy L γ / L) * I
    field_simp
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hzero : η.measure = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      change γ.measure.restrict (box L) univ = 0
      rw [Measure.restrict_apply_univ,
        γ.measure_eq_count (measurableSet_box L) (isBounded_box L)]
      change (n : ℝ≥0∞) = 0
      simp only [hn0, Nat.cast_zero]
    have hi : (∫ s in box L, bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)) = 0 := by
      rw [hb]
      change (∫ s in box L,
        ((η.measure (Icc 0 s)).toReal - s / L*(n : ℝ)) * Real.log ((L - s)/s)) = 0
      rw [hzero]
      simp [hn0]
    simp only [weightedDilationStatistic, dilatedBoxStatistic]
    change (boxCountDiscrepancy L γ / (n : ℝ)) * (if hn : 0 < n then _ else 0) = _
    rw [dite_eq_right hn, mul_zero, weightedBridgeStatistic, hi, mul_zero]

private theorem ennreal_sqrt_scale_ratio (v : ℝ≥0∞) {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L) :
    (2 * v ^ (1 / 2 : ℝ) * (ENNReal.ofReal (c * L)) ^ (1 / 2 : ℝ)) / ENNReal.ofReal L =
      (2 * (ENNReal.ofReal c) ^ (1 / 2 : ℝ)) *
        (v / ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
  let l := ENNReal.ofReal L
  let r := l ^ (1 / 2 : ℝ)
  have hl0 : l ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hL
  have hlt : l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr0 : r ≠ 0 := by dsimp [r]; positivity
  have hrt : r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hlt
  have hrsq : r * r = l := by
    dsimp [r]
    rw [← ENNReal.rpow_add (1 / 2 : ℝ) (1 / 2 : ℝ) hl0 hlt]
    norm_num
  have hlr : l / r = r := by
    rw [← hrsq, ENNReal.mul_div_cancel_right hr0 hrt]
  rw [ENNReal.ofReal_mul hc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change (2 * v ^ (1 / 2 : ℝ) * ((ENNReal.ofReal c) ^ (1 / 2 : ℝ) * r)) / l =
    (2 * (ENNReal.ofReal c) ^ (1 / 2 : ℝ)) * (v ^ (1 / 2 : ℝ) / r)
  symm
  apply (ENNReal.eq_div_iff hl0 hlt).mpr
  calc
    _ = (2 * (ENNReal.ofReal c) ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) * (l / r) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by rw [hlr]; ac_rfl

/-- A normalized version of (24), convenient for the sublinear conclusion. -/
theorem weightedBridgeFirstMoment_div_le {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    weightedBridgeFirstMoment P L / ENNReal.ofReal L ≤
      (2 * (ENNReal.ofReal (2 * C)) ^ (1 / 2 : ℝ)) *
        (boxCountDiscrepancySecondMoment P L / ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
  apply (ENNReal.div_le_div_right (weightedBridgeFirstMoment_le hP hI hC hV hL) _).trans_eq
  exact ennreal_sqrt_scale_ratio _ (by positivity) hL

/-- Equation (24)'s `o(L)` conclusion for the bridge observable. -/
theorem weightedBridgeFirstMoment_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => weightedBridgeFirstMoment P L / ENNReal.ofReal L)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hV
  have hbox : Tendsto (fun L : ℝ => boxCountDiscrepancySecondMoment P L /
      ENNReal.ofReal L) atTop (𝓝 0) := by
    apply hsub.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [boxCountDiscrepancySecondMoment_of_pos P hL]
  have ht := hbox.ennrpow_const (1 / 2 : ℝ)
  simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
  have hc : (2 * (ENNReal.ofReal (2 * C)) ^ (1 / 2 : ℝ)) ≠ ⊤ := by finiteness
  have hu := ENNReal.Tendsto.const_mul (a := 2 * (ENNReal.ofReal (2 * C)) ^ (1 / 2 : ℝ))
    ht (Or.inr hc)
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun L => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  apply weightedBridgeFirstMoment_div_le hP hI hC (fun t ht => ?_) hL
  simpa only [sub_zero] using hV 0 t ht

/-- The real-valued first absolute moment is `o(L)`. -/
theorem weightedBridgeFirstMoment_toReal_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (weightedBridgeFirstMoment P L).toReal / L) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (weightedBridgeFirstMoment_sublinear hP hI hV hsub)
  simp only [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change (weightedBridgeFirstMoment P L / ENNReal.ofReal L).toReal =
    (weightedBridgeFirstMoment P L).toReal / L
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hL.le]

/-- The absolute first moment of the zero-convention statistic in (24). -/
def weightedDilationFirstMoment (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  if hL : 0 < L then
    ∫⁻ γ, ENNReal.ofReal |weightedDilationStatistic L hL γ| ∂(P : Measure Configuration)
  else 0

theorem weightedDilationFirstMoment_eq_weightedBridgeFirstMoment {P : PointProcess}
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (L : ℝ) :
    weightedDilationFirstMoment P L = weightedBridgeFirstMoment P L := by
  by_cases hL : 0 < L
  · rw [weightedDilationFirstMoment, dite_eq_left hL, weightedBridgeFirstMoment]
    apply lintegral_congr_ae
    filter_upwards [hs] with γ hγ
    rw [weightedDilationStatistic_eq_weightedBridgeStatistic hL γ hγ]
  · simp [weightedDilationFirstMoment, hL, weightedBridgeFirstMoment,
      weightedBridgeStatistic, box]

/-- The precise first-moment estimate of (24), before rewriting its square roots
as ordinary real ones. -/
theorem weightedDilationFirstMoment_le {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {L : ℝ} (hL : 0 < L) :
    weightedDilationFirstMoment P L ≤
      2 * (boxCountDiscrepancySecondMoment P L) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 * C * L)) ^ (1 / 2 : ℝ) := by
  rw [weightedDilationFirstMoment_eq_weightedBridgeFirstMoment hs]
  exact weightedBridgeFirstMoment_le hP hI hC hV hL

theorem weightedDilationFirstMoment_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    Tendsto (fun L : ℝ => weightedDilationFirstMoment P L / ENNReal.ofReal L)
      atTop (𝓝 0) := by
  simpa only [weightedDilationFirstMoment_eq_weightedBridgeFirstMoment hs] using
    weightedBridgeFirstMoment_sublinear hP hI hV hsub

theorem weightedDilationFirstMoment_toReal_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    Tendsto (fun L : ℝ => (weightedDilationFirstMoment P L).toReal / L) atTop (𝓝 0) := by
  simpa only [weightedDilationFirstMoment_eq_weightedBridgeFirstMoment hs] using
    weightedBridgeFirstMoment_toReal_sublinear hP hI hV hsub

/-- The bridge representation is measurable as a function of the configuration. -/
theorem measurable_weightedBridgeStatistic {L : ℝ} (hL : 0 < L) :
    Measurable (weightedBridgeStatistic L) := by
  let F : Configuration × ℝ → ℝ := fun p =>
    localBridgeDiscrepancy L p * Real.log ((L - p.2)/p.2)
  have hF : Measurable F := by
    exact (measurable_localBridgeDiscrepancy L).mul
      (Real.measurable_log.comp ((measurable_const.sub measurable_snd).div measurable_snd))
  have hi : Measurable (fun γ => ∫ s in box L,
      bridgeCountDiscrepancy L s γ * Real.log ((L - s)/s)) := by
    convert (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (box L))).measurable using 1
    ext γ
    apply setIntegral_congr_fun (measurableSet_box L)
    intro s hs
    simp only [F, localBridgeDiscrepancy_eq hL γ hs]
  exact ((measurable_boxCountDiscrepancy L).div_const L).neg.mul hi

theorem integrable_weightedBridgeStatistic {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) : Integrable (weightedBridgeStatistic L) (P : Measure Configuration) := by
  have hv : boxCountDiscrepancySecondMoment P L ≠ ⊤ := by
    rw [boxCountDiscrepancySecondMoment_of_pos P hL]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV L hL.le)
  refine ⟨(measurable_weightedBridgeStatistic hL).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have ht : weightedBridgeFirstMoment P L < ⊤ :=
    lt_of_le_of_lt (weightedBridgeFirstMoment_le hP hI hC hV hL) (by finiteness)
  simpa only [weightedBridgeFirstMoment, Real.enorm_eq_ofReal_abs] using ht

theorem integrable_weightedDilationStatistic {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {L : ℝ} (hL : 0 < L) :
    Integrable (weightedDilationStatistic L hL) (P : Measure Configuration) := by
  apply (integrable_weightedBridgeStatistic hP hI hC hV hL).congr
  filter_upwards [hs] with γ hγ
  exact (weightedDilationStatistic_eq_weightedBridgeStatistic hL γ hγ).symm

/-- Equation (24) with the explicit admissible constant `2√(2C)`. -/
theorem weightedDilationFirstMoment_toReal_le {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {L : ℝ} (hL : 0 < L) :
    (weightedDilationFirstMoment P L).toReal ≤
      2 * Real.sqrt (2 * C) * Real.sqrt (L * (boxCountDiscrepancySecondMoment P L).toReal) := by
  have hv : boxCountDiscrepancySecondMoment P L ≠ ⊤ := by
    rw [boxCountDiscrepancySecondMoment_of_pos P hL]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV L hL.le)
  have ht : (2 * (boxCountDiscrepancySecondMoment P L) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (2 * C * L)) ^ (1 / 2 : ℝ)) ≠ ⊤ := by finiteness
  have he := ENNReal.toReal_mono ht (weightedDilationFirstMoment_le hP hI hC hV hs hL)
  have he' : (weightedDilationFirstMoment P L).toReal ≤
      2 * Real.sqrt ((boxCountDiscrepancySecondMoment P L).toReal) * Real.sqrt (2 * C * L) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * C * L), ← Real.sqrt_eq_rpow] using he
  convert he' using 1
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * C), Real.sqrt_mul hL.le]
  ring

/-- The real absolute expectation agrees with the extended first moment. -/
theorem integral_abs_weightedDilationStatistic_eq {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {L : ℝ} (hL : 0 < L) :
    (∫ γ, |weightedDilationStatistic L hL γ| ∂(P : Measure Configuration)) =
      (weightedDilationFirstMoment P L).toReal := by
  have hi : Integrable (fun γ => |weightedDilationStatistic L hL γ|)
      (P : Measure Configuration) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_weightedDilationStatistic hP hI hC hV hs hL).norm
  rw [weightedDilationFirstMoment, dite_eq_left hL]
  exact integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun γ => abs_nonneg _)) hi.aestronglyMeasurable

/-- The ordinary-expectation form of equation (24). -/
theorem integral_abs_weightedDilationStatistic_le {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {L : ℝ} (hL : 0 < L) :
    (∫ γ, |weightedDilationStatistic L hL γ| ∂(P : Measure Configuration)) ≤
      2 * Real.sqrt (2 * C) * Real.sqrt (L * (boxCountDiscrepancySecondMoment P L).toReal) := by
  rw [integral_abs_weightedDilationStatistic_eq hP hI hC hV hs hL]
  exact weightedDilationFirstMoment_toReal_le hP hI hC hV hs hL

/-- The ordinary absolute expectation in (24) is `o(L)` as `L → ∞`. -/
theorem integral_abs_weightedDilationStatistic_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (∫ γ, |weightedDilationStatistic L hL γ| ∂(P : Measure Configuration)) / L else 0)
      atTop (𝓝 0) := by
  have ht := weightedDilationFirstMoment_toReal_sublinear hP hI hV hsub hs
  obtain ⟨C, hC, hV⟩ := hV
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL]
  congr 1
  symm
  apply integral_abs_weightedDilationStatistic_eq hP hI hC (fun t ht => ?_) hs hL
  simpa only [sub_zero] using hV 0 t ht

end
end SineBetaDLR
end
