module

public import CollisionNoncollision.EquilibriumPotential
public import CollisionNoncollision.MarkovResolvent
public import Mathlib.Topology.MetricSpace.Contracting

/-! Bounded open-set penalties for the exact closed configuration form.
The construction uses the checked variational resolvent and Banach's fixed
point theorem; no additional form or stochastic assumption is introduced. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

/-- Multiplication by a measurable-set indicator on the actual reference `L²`. -/
def indicatorL2 {μ : Law} {O : Set Configuration} (hO : MeasurableSet O) :
    ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ := by
  let T : ConfigurationL2 μ → ConfigurationL2 μ := fun f =>
    ((Lp.memLp f).indicator hO.nullMeasurableSet).toLp (O.indicator (f : Configuration → ℝ))
  have hT (f : ConfigurationL2 μ) : (T f : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)]
      O.indicator (f : Configuration → ℝ) := ((Lp.memLp f).indicator hO.nullMeasurableSet).coeFn_toLp
  let L : ConfigurationL2 μ →ₗ[ℝ] ConfigurationL2 μ :=
    { toFun := T
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add f g, Lp.coeFn_add (T f) (T g)]
          with θ hsum hf hg hfg hTT
        rw [hsum, hTT, Pi.add_apply, hf, hg]
        by_cases hθ : θ ∈ O
        · simpa only [indicator_of_mem hθ, Pi.add_apply] using hfg
        · simp only [indicator_of_notMem hθ, zero_add]
      map_smul' c f := by
        change T (c • f) = c • T f
        apply Lp.ext
        filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c f, Lp.coeFn_smul c (T f)]
          with θ hcf hf hsm hTsm
        rw [hcf, hTsm, Pi.smul_apply, hf]
        by_cases hθ : θ ∈ O
        · simpa only [indicator_of_mem hθ, Pi.smul_apply] using hsm
        · simp only [indicator_of_notMem hθ, smul_zero] }
  exact L.mkContinuous 1 fun f => by
    simp only [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT f] with θ hθ
    change ‖(T f : Configuration → ℝ) θ‖ ≤ ‖(f : Configuration → ℝ) θ‖
    rw [hθ]
    by_cases hmem : θ ∈ O <;> simp [hmem]

theorem indicatorL2_apply_ae {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    (f : ConfigurationL2 μ) :
    (indicatorL2 hO f : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)]
      O.indicator (f : Configuration → ℝ) :=
  ((Lp.memLp f).indicator hO.nullMeasurableSet).coeFn_toLp

theorem indicatorL2_norm_le {μ : Law} {O : Set Configuration} (hO : MeasurableSet O) :
    ‖indicatorL2 (μ := μ) hO‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simp only [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [indicatorL2_apply_ae hO f] with θ hθ
  rw [hθ]
  by_cases hmem : θ ∈ O <;> simp [hmem]

/-- The bounded-penalty resolvent iteration, at the fixed parameter `n+1`. -/
def openPenaltyStep {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) (f : ConfigurationL2 μ) : ConfigurationL2 μ :=
  formResolvent μ (add_pos hn zero_lt_one)
    (n • (indicatorL2 hO (constantL2 μ 1) + indicatorL2 hO.compl f))

/-- The iteration is a strict contraction with the exact ratio `n/(n+1)`. -/
theorem contracting_openPenaltyStep {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    ContractingWith ⟨n / (n + 1), by positivity⟩ (openPenaltyStep (μ := μ) hO hn) := by
  constructor
  · change n / (n + 1) < 1
    exact (div_lt_one (by positivity : 0 < n + 1)).mpr (by linarith)
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    have hEq : openPenaltyStep hO hn f - openPenaltyStep hO hn g =
        formResolvent μ (add_pos hn zero_lt_one) (n • indicatorL2 hO.compl (f - g)) := by
      simp only [openPenaltyStep, ← map_sub, ← smul_sub]
      congr 2
      rw [map_sub]
      abel
    rw [hEq]
    have hR := (formResolvent μ (add_pos hn zero_lt_one)).le_opNorm (n • indicatorL2 hO.compl (f - g))
    have hI := (indicatorL2 (μ := μ) hO.compl).le_opNorm (f - g)
    have hbound : ‖indicatorL2 (μ := μ) hO.compl (f - g)‖ ≤ ‖f - g‖ := by
      exact hI.trans ((mul_le_mul_of_nonneg_right (indicatorL2_norm_le hO.compl) (norm_nonneg _)).trans_eq (one_mul _))
    calc
      _ ≤ (n + 1)⁻¹ * ‖n • indicatorL2 hO.compl (f - g)‖ :=
        hR.trans (mul_le_mul_of_nonneg_right (formResolvent_norm_le μ (add_pos hn zero_lt_one)) (norm_nonneg _))
      _ = (n + 1)⁻¹ * (n * ‖indicatorL2 hO.compl (f - g)‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
      _ ≤ (n + 1)⁻¹ * (n * ‖f - g‖) := by gcongr
      _ = (n / (n + 1)) * ‖f - g‖ := by ring

/-- An exact fixed point exists in the complete actual reference `L²` space. -/
theorem exists_openPenalty_fixedPoint {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    ∃ u : ConfigurationL2 μ, openPenaltyStep hO hn u = u := by
  obtain ⟨u, hu, _, _⟩ := (contracting_openPenaltyStep (μ := μ) hO hn).exists_fixedPoint 0 (by finiteness)
  exact ⟨u, hu⟩


theorem indicatorL2_add_compl {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    (f : ConfigurationL2 μ) : indicatorL2 hO f + indicatorL2 hO.compl f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (indicatorL2 hO f) (indicatorL2 hO.compl f),
    indicatorL2_apply_ae hO f, indicatorL2_apply_ae hO.compl f] with θ hsum hO' hOc'
  rw [hsum, Pi.add_apply, hO', hOc']
  by_cases hθ : θ ∈ O <;> simp [hθ]

theorem indicatorL2_inner {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    (f g : ConfigurationL2 μ) :
    ⟪indicatorL2 hO f, g⟫ = ∫ θ in O, (f : Configuration → ℝ) θ * g θ ∂(μ : Measure Configuration) := by
  rw [L2.inner_def, ← integral_indicator hO]
  apply integral_congr_ae
  filter_upwards [indicatorL2_apply_ae hO f] with θ hθ
  rw [hθ]
  by_cases hmem : θ ∈ O <;> simp [hmem, inner, mul_comm]

/-- The exact bounded-penalty solution, chosen by the strict contraction. -/
def openPenalty (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) : ConfigurationL2 μ :=
  (exists_openPenalty_fixedPoint (μ := μ) hO hn).choose

theorem openPenalty_fixedPoint (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    openPenaltyStep hO hn (openPenalty μ hO hn) = openPenalty μ hO hn :=
  (exists_openPenalty_fixedPoint (μ := μ) hO hn).choose_spec

/-- The checked graph equation for a finite measurable-set penalty. -/
theorem openPenalty_variational_graph (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    ∃ d : EnergyHilbert μ, (openPenalty μ hO hn, d) ∈ closedEnergyHilbertGraph μ ∧
      ∀ v w, (v, w) ∈ closedEnergyHilbertGraph μ →
        ⟪d, w⟫ + ⟪openPenalty μ hO hn, v⟫ + n * ⟪indicatorL2 hO (openPenalty μ hO hn), v⟫ =
          n * ⟪indicatorL2 hO (constantL2 μ 1), v⟫ := by
  let u := openPenalty μ hO hn
  let f := n • (indicatorL2 hO (constantL2 μ 1) + indicatorL2 hO.compl u)
  obtain ⟨d, hG, hEq⟩ := formResolvent_variational μ (add_pos hn zero_lt_one) f
  have hfix : formResolvent μ (add_pos hn zero_lt_one) f = u := openPenalty_fixedPoint μ hO hn
  rw [hfix] at hG hEq
  refine ⟨d, hG, ?_⟩
  intro v w hvw
  have hh := hEq v w hvw
  have hsplit := congrArg (fun x => ⟪x, v⟫) (indicatorL2_add_compl hO u)
  rw [inner_add_left] at hsplit
  change (n + 1) * ⟪u, v⟫ + ⟪d, w⟫ = ⟪n • (indicatorL2 hO (constantL2 μ 1) + indicatorL2 hO.compl u), v⟫ at hh
  rw [real_inner_smul_left, inner_add_left] at hh
  change ⟪d, w⟫ + ⟪u, v⟫ + n * ⟪indicatorL2 hO u, v⟫ = n * ⟪indicatorL2 hO (constantL2 μ 1), v⟫
  linear_combination hh + n * hsplit

                                                                  
theorem openPenalty_closedDomain (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) : ClosedDomain μ (openPenalty μ hO hn : Configuration → ℝ) := by
  obtain ⟨d, hG, _⟩ := openPenalty_variational_graph μ hO hn
  have hu := Lp.memLp (openPenalty μ hO hn)
  refine ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hu).mpr ⟨d, ?_, rfl⟩⟩
  rwa [Lp.toLp_coeFn]

/-- Literal weak penalty equation for every test in the actual closed domain. -/
theorem openPenalty_variational {μ : Law} (hclos : Closable μ)
    {O : Set Configuration} (hO : MeasurableSet O) {n : ℝ} (hn : 0 < n)
    (v : Configuration → ℝ) (hv : ClosedDomain μ v) :
    energyBilinear μ (openPenalty μ hO hn) v +
      (∫ θ, (openPenalty μ hO hn) θ * v θ ∂(μ : Measure Configuration)) +
      n * (∫ θ in O, (openPenalty μ hO hn) θ * v θ ∂(μ : Measure Configuration)) =
      n * (∫ θ in O, v θ ∂(μ : Measure Configuration)) := by
  obtain ⟨d, hG, hEq⟩ := openPenalty_variational_graph μ hO hn
  have hu := Lp.memLp (openPenalty μ hO hn)
  have hvLp := hv.choose_spec.1
  obtain ⟨w, hV, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hvLp).mp hv.choose_spec
  have hG' : (hu.toLp (openPenalty μ hO hn : Configuration → ℝ), d) ∈ closedEnergyHilbertGraph μ := by
    rwa [Lp.toLp_coeFn]
  have hh := hEq (hvLp.toLp v) w hV
  rw [indicatorL2_inner hO, indicatorL2_inner hO] at hh
  rw [energyBilinear_eq_energyHilbert_inner hclos hu hvLp hG' hV,
    ← inner_toLp_eq_integral_mul hu hvLp, Lp.toLp_coeFn]
  convert hh using 1
  · congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hvLp.coeFn_toLp] with θ hθ
    rw [hθ]
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hvLp.coeFn_toLp,
      ae_restrict_of_ae ((memLp_const (1 : ℝ)).coeFn_toLp)] with θ hθ h1
    change (constantL2 μ 1 : Configuration → ℝ) θ = 1 at h1
    rw [hθ, h1, one_mul]


theorem indicatorL2_isSymmetric {μ : Law} {O : Set Configuration} (hO : MeasurableSet O) :
    (indicatorL2 (μ := μ) hO).IsSymmetric := by
  intro f g
  change ⟪indicatorL2 hO f, g⟫ = ⟪f, indicatorL2 hO g⟫
  rw [indicatorL2_inner hO, ← real_inner_comm f (indicatorL2 hO g), indicatorL2_inner hO]
  apply integral_congr_ae
  filter_upwards [] with θ
  ring

theorem indicatorL2_idem {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    (f : ConfigurationL2 μ) : indicatorL2 hO (indicatorL2 hO f) = indicatorL2 hO f := by
  apply Lp.ext
  filter_upwards [indicatorL2_apply_ae hO (indicatorL2 hO f), indicatorL2_apply_ae hO f] with θ h1 h2
  rw [h1]
  by_cases hθ : θ ∈ O
  · exact indicator_of_mem hθ _
  · rw [indicator_of_notMem hθ, h2, indicator_of_notMem hθ]

theorem inner_indicatorL2_indicatorL2 {μ : Law} {O : Set Configuration} (hO : MeasurableSet O)
    (f g : ConfigurationL2 μ) : ⟪indicatorL2 hO f, indicatorL2 hO g⟫ = ⟪indicatorL2 hO f, g⟫ := by
  have hs := (indicatorL2_isSymmetric hO) f (indicatorL2 hO g)
  change ⟪indicatorL2 hO f, indicatorL2 hO g⟫ = ⟪f, indicatorL2 hO (indicatorL2 hO g)⟫ at hs
  rw [indicatorL2_idem] at hs
  exact hs.trans ((indicatorL2_isSymmetric hO) f g).symm

/-- Finite-penalty objective in the exact energy graph, with coefficient one
on both energy and mass. -/
def openPenaltyObjective (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℝ) (p : ConfigurationL2 μ × EnergyHilbert μ) : ℝ :=
  ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + n * ‖indicatorL2 hO (p.1 - constantL2 μ 1)‖ ^ 2

/-- Exact quadratic minimum identity; the gap controls the full closed graph norm. -/
theorem openPenalty_objective_gap (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) {d : EnergyHilbert μ}
    (hEq : ∀ v w, (v, w) ∈ closedEnergyHilbertGraph μ →
      ⟪d, w⟫ + ⟪openPenalty μ hO hn, v⟫ + n * ⟪indicatorL2 hO (openPenalty μ hO hn), v⟫ =
        n * ⟪indicatorL2 hO (constantL2 μ 1), v⟫)
    (hG : (openPenalty μ hO hn, d) ∈ closedEnergyHilbertGraph μ)
    {v : ConfigurationL2 μ} {w : EnergyHilbert μ} (hv : (v, w) ∈ closedEnergyHilbertGraph μ) :
    openPenaltyObjective μ hO n (v, w) =
      openPenaltyObjective μ hO n (openPenalty μ hO hn, d) +
      ‖v - openPenalty μ hO hn‖ ^ 2 + ‖w - d‖ ^ 2 +
      n * ‖indicatorL2 hO (v - openPenalty μ hO hn)‖ ^ 2 := by
  let u := openPenalty μ hO hn
  let I := indicatorL2 (μ := μ) hO
  let c := constantL2 μ 1
  have hself := hEq u d hG
  have htest := hEq v w hv
  rw [← inner_indicatorL2_indicatorL2 hO u u,
    ← inner_indicatorL2_indicatorL2 hO c u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq (F := EnergyHilbert μ), real_inner_self_eq_norm_sq] at hself
  rw [← inner_indicatorL2_indicatorL2 hO u v, ← inner_indicatorL2_indicatorL2 hO c v] at htest
  change ‖v‖ ^ 2 + ‖w‖ ^ 2 + n * ‖I (v - c)‖ ^ 2 =
    (‖u‖ ^ 2 + ‖d‖ ^ 2 + n * ‖I (u - c)‖ ^ 2) + ‖v - u‖ ^ 2 + ‖w - d‖ ^ 2 + n * ‖I (v - u)‖ ^ 2
  rw [map_sub, map_sub, map_sub]
  simp_rw [norm_sub_sq_real]
  rw [real_inner_comm u v, real_inner_comm (F := EnergyHilbert μ) d w,
    real_inner_comm (I c) (I v), real_inner_comm (I c) (I u), real_inner_comm (I u) (I v)]
  change ‖d‖ ^ 2 + ‖u‖ ^ 2 + n * ‖I u‖ ^ 2 = n * ⟪I c, I u⟫ at hself
  change ⟪d, w⟫ + ⟪u, v⟫ + n * ⟪I u, I v⟫ = n * ⟪I c, I v⟫ at htest
  linear_combination 2 * htest - 2 * hself

/-- The finite penalty objective attains its minimum on the exact closed graph. -/
theorem openPenalty_minimizes (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    ∃ d : EnergyHilbert μ, (openPenalty μ hO hn, d) ∈ closedEnergyHilbertGraph μ ∧
      ∀ v w, (v, w) ∈ closedEnergyHilbertGraph μ →
        openPenaltyObjective μ hO n (openPenalty μ hO hn, d) ≤ openPenaltyObjective μ hO n (v, w) := by
  obtain ⟨d, hG, hEq⟩ := openPenalty_variational_graph μ hO hn
  refine ⟨d, hG, fun v w hv => ?_⟩
  rw [openPenalty_objective_gap μ hO hn hEq hG hv]
  have h1 := sq_nonneg ‖v - openPenalty μ hO hn‖
  have h2 := sq_nonneg ‖w - d‖
  have h3 := mul_nonneg hn.le (sq_nonneg ‖indicatorL2 hO (v - openPenalty μ hO hn)‖)
  linarith

/-- The exact energy coordinate of the finite-penalty solution. -/
def openPenaltyGradient (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) : EnergyHilbert μ :=
  (openPenalty_variational_graph μ hO hn).choose

theorem openPenaltyGradient_mem (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    (openPenalty μ hO hn, openPenaltyGradient μ hO hn) ∈ closedEnergyHilbertGraph μ :=
  (openPenalty_variational_graph μ hO hn).choose_spec.1

theorem openPenaltyGradient_variational (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) : ∀ v w, (v, w) ∈ closedEnergyHilbertGraph μ →
      ⟪openPenaltyGradient μ hO hn, w⟫ + ⟪openPenalty μ hO hn, v⟫ +
      n * ⟪indicatorL2 hO (openPenalty μ hO hn), v⟫ =
      n * ⟪indicatorL2 hO (constantL2 μ 1), v⟫ :=
  (openPenalty_variational_graph μ hO hn).choose_spec.2

theorem openPenaltyObjective_min_le (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) {v : ConfigurationL2 μ} {w : EnergyHilbert μ}
    (hv : (v, w) ∈ closedEnergyHilbertGraph μ) :
    openPenaltyObjective μ hO n (openPenalty μ hO hn, openPenaltyGradient μ hO hn) ≤
      openPenaltyObjective μ hO n (v, w) := by
  rw [openPenalty_objective_gap μ hO hn (openPenaltyGradient_variational μ hO hn)
    (openPenaltyGradient_mem μ hO hn) hv]
  have h1 := sq_nonneg ‖v - openPenalty μ hO hn‖
  have h2 := sq_nonneg ‖w - openPenaltyGradient μ hO hn‖
  have h3 := mul_nonneg hn.le (sq_nonneg ‖indicatorL2 hO (v - openPenalty μ hO hn)‖)
  linarith

end
end CollisionNoncollision
