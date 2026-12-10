module

public import CollisionNoncollision.OpenOccupationRenewal
public import CollisionNoncollision.ConditionalPathRestartWeighted
public import CollisionNoncollision.OpenPenalty

/-! Deterministic restart of the bounded occupation-survival response. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

theorem measurable_pathShift_realTime_joint :
    Measurable (fun p : ℝ × Path => pathShift p.1.toNNReal p.2) := by
  change @Measurable (ℝ × Path) Path _
    (MeasurableSpace.comap (fun ω : Path => ω.val) inferInstance) _
  rw [measurable_comap_iff]
  exact measurable_pi_iff.mpr fun t => measurable_pathEval_joint.comp
    ((((measurable_real_toNNReal.comp measurable_fst).add measurable_const)).prodMk measurable_snd)

def openSurvivalPath (O : Set Configuration) (n : ℝ) (ω : Path) : ℝ :=
  (openSurvivalLaplace O n ω).toReal

def openSurvivalResponse {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (O : Set Configuration) (n : ℝ) (θ : Configuration) : ℝ :=
  ∫ ω, openSurvivalPath O n ω ∂X.laws θ

theorem measurable_openSurvivalPath {O : Set Configuration} (hO : MeasurableSet O) (n : ℝ) :
    Measurable (openSurvivalPath O n) := (measurable_openSurvivalLaplace hO n).ennreal_toReal

theorem openSurvivalPath_mem_Icc (O : Set Configuration) {n : ℝ} (hn : 0 ≤ n) (ω : Path) :
    openSurvivalPath O n ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (openSurvivalLaplace_le_one O hn ω)
  simpa only [ENNReal.toReal_one, openSurvivalPath] using h

theorem measurable_openSurvivalResponse {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) (n : ℝ) :
    Measurable (openSurvivalResponse X O n) :=
  (measurable_openSurvivalPath hO n).stronglyMeasurable.integral_kernel.measurable

theorem openSurvivalResponse_mem_Icc {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) {n : ℝ} (hn : 0 ≤ n) (θ : Configuration) :
    openSurvivalResponse X O n θ ∈ Icc (0 : ℝ) 1 := by
  let : IsMarkovKernel X.laws := X.markov
  have hi : Integrable (openSurvivalPath O n) (X.laws θ) :=
    Integrable.of_bound (measurable_openSurvivalPath hO n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (openSurvivalPath_mem_Icc O hn ω).1]
        exact (openSurvivalPath_mem_Icc O hn ω).2)
  refine ⟨integral_nonneg fun ω => (openSurvivalPath_mem_Icc O hn ω).1, ?_⟩
  calc
    _ ≤ ∫ _ : Path, (1 : ℝ) ∂X.laws θ :=
      integral_mono hi (integrable_const 1) (fun ω => (openSurvivalPath_mem_Icc O hn ω).2)
    _ = 1 := by simp

def openSurvivalRestartAverage {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (O : Set Configuration) (n s : ℝ) (θ : Configuration) : ℝ :=
  ∫ ω, openOccupationRate Oᶜ ω s * openSurvivalPath O n (pathShift s.toNNReal ω) ∂X.laws θ

theorem measurable_openSurvivalRestartAverage_joint {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) (n : ℝ) :
    Measurable (fun p : ℝ × Configuration => openSurvivalRestartAverage X O n p.1 p.2) := by
  let : IsMarkovKernel X.laws := X.markov
  let κ : Kernel (ℝ × Configuration) Path := X.laws.comap Prod.snd measurable_snd
  have hm : Measurable (fun p : (ℝ × Configuration) × Path =>
      openOccupationRate Oᶜ p.2 p.1.1 *
        openSurvivalPath O n (pathShift p.1.1.toNNReal p.2)) :=
    ((measurable_openOccupationRate_joint hO.compl).comp
      (measurable_fst.fst.prodMk measurable_snd)).mul
      ((measurable_openSurvivalPath hO n).comp
        (measurable_pathShift_realTime_joint.comp (measurable_fst.fst.prodMk measurable_snd)))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem ae_openSurvivalRestartAverage_eq_transition {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 ≤ n) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      openSurvivalRestartAverage X O n s θ =
        transition X.laws s.toNNReal (Oᶜ.indicator (openSurvivalResponse X O n)) θ := by
  have hResp := measurable_openSurvivalResponse X hO n
  apply (Measure.ae_ae_comm (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := (μ : Measure Configuration))
    (measurableSet_eq_fun (measurable_openSurvivalRestartAverage_joint X hO n)
      (measurable_transition_realTime_joint X (hResp.indicator hO.compl)))).mp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hRestart := ae_of_quasiEverywhere (quasiEverywhere_integral_weighted_pathShift hcl X
    s.toNNReal (Real.toNNReal_pos.mpr hs))
  filter_upwards [hRestart] with θ hθ
  have hh := hθ (openSurvivalPath O n) (measurable_openSurvivalPath hO n)
    (openSurvivalPath_mem_Icc O hn) (fun ω => openOccupationRate Oᶜ ω s)
    (((measurable_const.indicator hO.compl).sumElim measurable_const).comp
      (measurable_pathEval_of_le (s := s.toNNReal) le_rfl))
    (fun ω => openOccupationRate_mem_Icc Oᶜ ω s)
  change openSurvivalRestartAverage X O n s θ = _ at hh
  rw [hh]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    cases he : ω.val s.toNNReal with
    | inl γ =>
      by_cases hγ : γ ∈ O <;> simp [openOccupationRate, openSurvivalResponse, he, onState, hγ]
    | inr u => simp [openOccupationRate, he, onState]

theorem ofReal_openSurvivalPath {O : Set Configuration} {n : ℝ} (hn : 0 ≤ n) (ω : Path) :
    ENNReal.ofReal (openSurvivalPath O n ω) = openSurvivalLaplace O n ω :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (openSurvivalLaplace_le_one O hn ω))

theorem ofReal_openSurvivalResponse {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) {n : ℝ} (hn : 0 ≤ n) (θ : Configuration) :
    ENNReal.ofReal (openSurvivalResponse X O n θ) =
      ∫⁻ ω, openSurvivalLaplace O n ω ∂X.laws θ := by
  let : IsMarkovKernel X.laws := X.markov
  have hi : Integrable (openSurvivalPath O n) (X.laws θ) :=
    Integrable.of_bound (measurable_openSurvivalPath hO n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (openSurvivalPath_mem_Icc O hn ω).1]
        exact (openSurvivalPath_mem_Icc O hn ω).2)
  rw [openSurvivalResponse, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => (openSurvivalPath_mem_Icc O hn ω).1)]
  exact lintegral_congr fun ω => ofReal_openSurvivalPath hn ω

theorem ofReal_openSurvivalRestartAverage {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) {n : ℝ} (hn : 0 ≤ n) (s : ℝ) (θ : Configuration) :
    ENNReal.ofReal (openSurvivalRestartAverage X O n s θ) =
      ∫⁻ ω, ENNReal.ofReal (openOccupationRate Oᶜ ω s) *
        openSurvivalLaplace O n (pathShift s.toNNReal ω) ∂X.laws θ := by
  let : IsMarkovKernel X.laws := X.markov
  have hm : Measurable (fun ω => openOccupationRate Oᶜ ω s * openSurvivalPath O n (pathShift s.toNNReal ω)) :=
    ((measurable_openOccupationRate_joint hO.compl).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_openSurvivalPath hO n).comp (measurable_pathShift _))
  have hb (ω : Path) : openOccupationRate Oᶜ ω s * openSurvivalPath O n (pathShift s.toNNReal ω) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (openOccupationRate_mem_Icc Oᶜ ω s).1 (openSurvivalPath_mem_Icc O hn _).1, ?_⟩
    calc
      _ ≤ 1 * 1 := mul_le_mul (openOccupationRate_mem_Icc Oᶜ ω s).2
        (openSurvivalPath_mem_Icc O hn _).2 (openSurvivalPath_mem_Icc O hn _).1 zero_le_one
      _ = 1 := one_mul _
  have hi : Integrable (fun ω => openOccupationRate Oᶜ ω s * openSurvivalPath O n (pathShift s.toNNReal ω)) (X.laws θ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
      exact (hb ω).2)
  rw [openSurvivalRestartAverage, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => (hb ω).1)]
  apply lintegral_congr
  intro ω
  rw [ENNReal.ofReal_mul (openOccupationRate_mem_Icc Oᶜ ω s).1, ofReal_openSurvivalPath hn]

/-- Expected positive renewal before applying deterministic restart. -/
theorem openSurvivalResponse_renewal_before_restart {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) {n : ℝ} (hn : 0 ≤ n) (θ : Configuration)
    (halive : ∀ᵐ ω ∂X.laws θ, ∀ s, ω.val s ≠ cemetery) :
    ENNReal.ofReal (openSurvivalResponse X O n θ) = ENNReal.ofReal (1 / (n + 1)) +
      ∫⁻ s in Ici (0 : ℝ),
        (ENNReal.ofReal n * ENNReal.ofReal (Real.exp (-(n + 1) * s))) *
          ENNReal.ofReal (openSurvivalRestartAverage X O n s θ) := by
  let : IsMarkovKernel X.laws := X.markov
  let F (p : ℝ × Path) : ℝ≥0∞ :=
    (ENNReal.ofReal n * ENNReal.ofReal (openOccupationRate Oᶜ p.2 p.1) *
      ENNReal.ofReal (Real.exp (-(n + 1) * p.1))) *
        openSurvivalLaplace O n (pathShift p.1.toNNReal p.2)
  have hF : Measurable F := by
    exact ((measurable_const.mul (measurable_openOccupationRate_joint hO.compl).ennreal_ofReal).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).ennreal_ofReal).mul
      ((measurable_openSurvivalLaplace hO n).comp measurable_pathShift_realTime_joint)
  rw [ofReal_openSurvivalResponse X hO hn]
  calc
    _ = ∫⁻ ω, (ENNReal.ofReal (1 / (n + 1)) + ∫⁻ s in Ici (0 : ℝ), F (s, ω)) ∂X.laws θ := by
      apply lintegral_congr_ae
      filter_upwards [halive] with ω hω
      exact openSurvivalLaplace_renewal hO hn ω hω
    _ = ENNReal.ofReal (1 / (n + 1)) +
        ∫⁻ ω, (∫⁻ s in Ici (0 : ℝ), F (s, ω)) ∂X.laws θ := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (1 / (n + 1)) +
        ∫⁻ s in Ici (0 : ℝ), ∫⁻ ω, F (s, ω) ∂X.laws θ := by
      congr 1
      exact (lintegral_lintegral_swap (μ := volume.restrict (Ici (0 : ℝ)))
        (ν := X.laws θ) (f := fun s ω => F (s, ω)) hF.aemeasurable).symm
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro s
      rw [ofReal_openSurvivalRestartAverage X hO hn]
      have hm : Measurable (fun ω : Path => ENNReal.ofReal (openOccupationRate Oᶜ ω s) *
          openSurvivalLaplace O n (pathShift s.toNNReal ω)) :=
        (((measurable_openOccupationRate_joint hO.compl).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
          ((measurable_openSurvivalLaplace hO n).comp (measurable_pathShift _))
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro ω
      dsimp only [F]
      ac_rfl

/-- The exact scalar resolvent-renewal equation for the actual path response. -/
theorem ae_openSurvivalResponse_renewal {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 ≤ n) :
    ∀ᵐ θ ∂(μ : Measure Configuration), openSurvivalResponse X O n θ = 1 / (n + 1) +
      n * (∫ s in Ici (0 : ℝ), Real.exp (-(n + 1) * s) *
        transition X.laws s.toNNReal (Oᶜ.indicator (openSurvivalResponse X O n)) θ) := by
  let g := Oᶜ.indicator (openSurvivalResponse X O n)
  have hg : Measurable g := (measurable_openSurvivalResponse X hO n).indicator hO.compl
  have hg01 (γ : Configuration) : g γ ∈ Icc (0 : ℝ) 1 := by
    by_cases hγ : γ ∈ Oᶜ
    · simpa only [g, indicator_of_mem hγ] using openSurvivalResponse_mem_Icc X hO hn γ
    · simp only [g, indicator_of_notMem hγ, mem_Icc]; norm_num
  have hAlive := ae_of_quasiEverywhere (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl)
  filter_upwards [hAlive, ae_openSurvivalRestartAverage_eq_transition hcl X hO hn] with θ hθAlive hθRestart
  have hrestart : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      openSurvivalRestartAverage X O n s θ = transition X.laws s.toNNReal g θ := by
    rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
    exact hθRestart
  have hTm : Measurable (fun s : ℝ => transition X.laws s.toNNReal g θ) :=
    (measurable_transition_realTime_joint X hg).comp (measurable_id.prodMk measurable_const)
  have hT01 (s : ℝ) : transition X.laws s.toNNReal g θ ∈ Icc (0 : ℝ) 1 :=
    transition_mem_Icc X θ hg zero_le_one hg01 s.toNNReal
  let L : ℝ≥0∞ := ∫⁻ s in Ici (0 : ℝ),
    ENNReal.ofReal (Real.exp (-(n + 1) * s) * transition X.laws s.toNNReal g θ)
  have hLfinite : L ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    change L ≤ ENNReal.ofReal (1 / (n + 1))
    rw [← lintegral_exp_neg_mul_Ici (by linarith : 0 < n + 1)]
    apply lintegral_mono
    intro s
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hT01 s).2 (Real.exp_pos _).le).trans_eq (mul_one _))
  have hRm : Measurable (fun s : ℝ => ENNReal.ofReal
      (Real.exp (-(n + 1) * s) * transition X.laws s.toNNReal g θ)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hTm).ennreal_ofReal
  have hR : ENNReal.ofReal (openSurvivalResponse X O n θ) =
      ENNReal.ofReal (1 / (n + 1)) + ENNReal.ofReal n * L := by
    rw [openSurvivalResponse_renewal_before_restart X hO hn θ hθAlive]
    congr 1
    rw [← lintegral_const_mul _ hRm]
    apply lintegral_congr_ae
    filter_upwards [hrestart] with s hs
    rw [hs, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_assoc _ _ _
  have hLR : (∫ s in Ici (0 : ℝ), Real.exp (-(n + 1) * s) * transition X.laws s.toNNReal g θ) = L.toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (hT01 s).1)
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hTm).aestronglyMeasurable)
  have hh := congrArg ENNReal.toReal hR
  rw [ENNReal.toReal_ofReal (openSurvivalResponse_mem_Icc X hO hn θ).1,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfinite),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (n + 1)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hn, ← hLR] at hh
  exact hh

end
end CollisionNoncollision
