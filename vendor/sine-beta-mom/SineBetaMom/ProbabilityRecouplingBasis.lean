module

public import SineBetaMom.ProbabilityRecouplingCells
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace SineBetaMom

private theorem countable_measure_sphere_ne_zero {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [IsFiniteMeasure ν] (c : E) :
    {r : ℝ | ν (sphere c r) ≠ 0}.Countable := by
  have hDisj : Pairwise (Disjoint on fun r : ℝ => sphere c r) := by
    intro r s h
    refine Set.disjoint_left.mpr fun _ hr hs => h ?_
    exact hr.symm.trans hs
  have hSum := tsum_meas_le_meas_iUnion_of_disjoint ν
    (fun _ => isClosed_sphere.measurableSet) hDisj
  exact Summable.countable_support_ennreal (ne_top_of_le_ne_top (measure_ne_top ν _) hSum)

private theorem exists_radius_measure_sphere_zero {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [IsFiniteMeasure ν] (c : E) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ν (sphere c r) = 0 := by
  by_contra h
  have hSub : Ioo a b ⊆ {r : ℝ | ν (sphere c r) ≠ 0} :=
    fun r hr hz => h ⟨r,hr,hz⟩
  exact (not_le_of_gt hab) ((Cardinal.Real.Ioo_countable_iff (x := a) (y := b)).mp ((countable_measure_sphere_ne_zero ν c).mono hSub))

/-- A countable family of balls with null spheres and arbitrarily small
neighborhoods around each point. -/
structure ProbabilityRecouplingBalls (E : Type*) [MetricSpace E] [MeasurableSpace E] (ν : Measure E) where
  center : ℕ → E
  radius : ℕ → ℝ
  null_sphere : ∀ j, ν (sphere (center j) (radius j)) = 0
  small_ball : ∀ x ε, 0 < ε → ∃ j, x ∈ ball (center j) (radius j) ∧
    ∀ y ∈ ball (center j) (radius j), dist y x < ε

theorem exists_probabilityRecouplingBalls {E : Type*} [MetricSpace E] [SeparableSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsFiniteMeasure ν] :
    Nonempty (ProbabilityRecouplingBalls E ν) := by
  obtain ⟨c,hDense⟩ := exists_dense_seq E
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by dsimp only [a]; positivity
  have hR (q : ℕ × ℕ) : ∃ r ∈ Ioo (a q.2) (2*a q.2), ν (sphere (c q.1) r) = 0 :=
    exists_radius_measure_sphere_zero ν (c q.1) (by linarith [ha q.2])
  choose r hr hNull using hR
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  refine ⟨⟨fun j => c (e.symm j).1, fun j => r (e.symm j), fun j => hNull _, ?_⟩⟩
  intro x ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hDense x (a k) (ha k)
  refine ⟨e (j,k), ?_⟩
  simp only [e.symm_apply_apply]
  have hx : x ∈ ball (c j) (r (j,k)) := hj.trans (hr (j,k)).1
  refine ⟨hx,fun y hy => ?_⟩
  have h' := (dist_triangle_right y x (c j)).trans_lt (add_lt_add hy hx)
  have hk' : a k < ε/4 := hk
  linarith [((hr (j,k)).2 : r (j,k) < 2*a k)]

/-- Record membership in the countable family of null-boundary balls. -/
noncomputable def probabilityRecouplingCode {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {ν : Measure E} (B : ProbabilityRecouplingBalls E ν) (x : E) (j : ℕ) : Bool :=
  open Classical in
  if x ∈ ball (B.center j) (B.radius j) then true else false

theorem measurable_probabilityRecouplingCode {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} (B : ProbabilityRecouplingBalls E ν) :
    Measurable (probabilityRecouplingCode B) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite isOpen_ball.measurableSet measurable_const measurable_const

theorem probabilityRecouplingCode_eq_true {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {ν : Measure E} (B : ProbabilityRecouplingBalls E ν) (x : E) (j : ℕ) :
    probabilityRecouplingCode B x j = true ↔ x ∈ ball (B.center j) (B.radius j) := by
  simp [probabilityRecouplingCode]

private theorem probabilityRecouplingCode_eventually_coord_eq
    {E : Type*} [MetricSpace E] [MeasurableSpace E] {ν : Measure E}
    (B : ProbabilityRecouplingBalls E ν) {f : ℕ → E} {y : E} (h : Tendsto f atTop (𝓝 y))
    (j : ℕ) (hY : y ∉ sphere (B.center j) (B.radius j)) :
    ∀ᶠ n in atTop, probabilityRecouplingCode B (f n) j = probabilityRecouplingCode B y j := by
  have hD : Tendsto (fun n => dist (f n) (B.center j)) atTop (𝓝 (dist y (B.center j))) :=
    h.dist tendsto_const_nhds
  rcases lt_or_gt_of_ne hY with hy | hy
  · filter_upwards [hD.eventually_lt_const hy] with n hn
    simp only [probabilityRecouplingCode, Metric.mem_ball, ite_eq_left hn, ite_eq_left hy]
  · filter_upwards [hD.eventually_const_lt hy] with n hn
    simp only [probabilityRecouplingCode, Metric.mem_ball, ite_eq_right (not_lt_of_gt hn),
      ite_eq_right (not_lt_of_gt hy)]

private theorem probabilityRecouplingCode_eventually_mem_cell
    {E : Type*} [MetricSpace E] [MeasurableSpace E] {ν : Measure E}
    (B : ProbabilityRecouplingBalls E ν) {f : ℕ → E} {y : E} (h : Tendsto f atTop (𝓝 y))
    (hY : ∀ j, y ∉ sphere (B.center j) (B.radius j)) (p : List Bool) :
    ∀ᶠ n in atTop, (probabilityRecouplingCode B (f n) ∈ binaryPrefixCell p) ↔
      probabilityRecouplingCode B y ∈ binaryPrefixCell p := by
  induction p with
  | nil => exact Eventually.of_forall fun _ => Iff.rfl
  | cons b p ih =>
    filter_upwards [ih, probabilityRecouplingCode_eventually_coord_eq B h p.length (hY p.length)]
      with n hn hBit
    simp only [binaryPrefixCell, mem_inter_iff, mem_ofPred_eq, hn, hBit]

/-- All finite coded prefix masses converge under convergence in probability. -/
theorem tendsto_real_binaryPrefixCell_of_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hfg : TendstoInMeasure μ f atTop g)
    (B : ProbabilityRecouplingBalls E (μ.map g)) (p : List Bool) :
    Tendsto (fun n => ((μ.map (f n)).map (probabilityRecouplingCode B)).real (binaryPrefixCell p))
      atTop (𝓝 (((μ.map g).map (probabilityRecouplingCode B)).real (binaryPrefixCell p))) := by
  let X (n : ℕ) := probabilityRecouplingCode B ∘ f n
  let Y := probabilityRecouplingCode B ∘ g
  let C := binaryPrefixCell p
  have hC : MeasurableSet C := measurableSet_binaryPrefixCell p
  have hXM (n : ℕ) : Measurable (X n) := (measurable_probabilityRecouplingCode B).comp (hf n)
  have hYM : Measurable Y := (measurable_probabilityRecouplingCode B).comp hg
  have hnAvoid : ∀ᵐ ω ∂μ, ∀ j, g ω ∉ sphere (B.center j) (B.radius j) := by
    apply ae_all_iff.mpr
    intro j
    have h0 := B.null_sphere j
    rw [Measure.map_apply hg isClosed_sphere.measurableSet] at h0
    exact measure_eq_zero_iff_ae_notMem.mp h0
  let U (n : ℕ) := (X n ⁻¹' C).indicator (fun _ : Ω => (1 : ℝ))
  let V := (Y ⁻¹' C).indicator (fun _ : Ω => (1 : ℝ))
  have hIntU (n : ℕ) : (∫ ω, U n ω ∂μ) = ((μ.map (f n)).map (probabilityRecouplingCode B)).real C := by
    unfold U
    rw [integral_indicator_const _ (hXM n hC), smul_eq_mul, mul_one,
      Measure.map_map (measurable_probabilityRecouplingCode B) (hf n)]
    change μ.real (X n ⁻¹' C) = (μ.map (X n)).real C
    simp only [measureReal_def, Measure.map_apply (hXM n) hC]
  have hIntV : (∫ ω, V ω ∂μ) = ((μ.map g).map (probabilityRecouplingCode B)).real C := by
    unfold V
    rw [integral_indicator_const _ (hYM hC), smul_eq_mul, mul_one,
      Measure.map_map (measurable_probabilityRecouplingCode B) hg]
    change μ.real (Y ⁻¹' C) = (μ.map Y).real C
    simp only [measureReal_def, Measure.map_apply hYM hC]
  change Tendsto (fun n => ((μ.map (f n)).map (probabilityRecouplingCode B)).real C)
    atTop (𝓝 (((μ.map g).map (probabilityRecouplingCode B)).real C))
  simp_rw [← hIntU, ← hIntV]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,_,hAE⟩ := (hfg.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ : Ω => 1)
  · intro n
    exact (measurable_const.indicator (hXM _ hC)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro ω
    by_cases h : ω ∈ X (ns (ms n)) ⁻¹' C <;> simp [U,h]
  · filter_upwards [hAE,hnAvoid] with ω hω hN
    apply tendsto_const_nhds.congr'
    filter_upwards [probabilityRecouplingCode_eventually_mem_cell B hω hN p] with n hEq
    have h' : (ω ∈ X (ns (ms n)) ⁻¹' C) ↔ ω ∈ Y ⁻¹' C := hEq
    by_cases h : ω ∈ X (ns (ms n)) ⁻¹' C
    · simp only [U,V,indicator_of_mem h,indicator_of_mem (h'.mp h)]
    · simp only [U,V,indicator_of_notMem h,indicator_of_notMem (h ∘ h'.mpr)]

/-- Agreement of every finite prefix eventually implies convergence of the
underlying points in the original metric. -/
theorem tendsto_of_probabilityRecouplingCodes {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {ν : Measure E} (B : ProbabilityRecouplingBalls E ν) {f : ℕ → E} {g : E}
    (h : ∀ k, ∀ᶠ n in atTop,
      binaryPrefix (probabilityRecouplingCode B (f n)) k =
        binaryPrefix (probabilityRecouplingCode B g) k) :
    Tendsto f atTop (𝓝 g) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hg,hSmall⟩ := B.small_ball g ε hε
  filter_upwards [h (j+1)] with n hn
  have hBit := binaryPrefix_eval_eq_of_eq (Nat.lt_succ_self j) hn
  exact hSmall _ ((probabilityRecouplingCode_eq_true B _ _).mp
    (hBit.trans ((probabilityRecouplingCode_eq_true B _ _).mpr hg)))

end SineBetaMom

end
