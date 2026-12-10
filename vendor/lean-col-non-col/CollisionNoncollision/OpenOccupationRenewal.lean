module

public import CollisionNoncollision.OpenOccupationCalculus
public import CollisionNoncollision.OpenTriangleLaplace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Positive occupation-survival renewal and its Laplace transform. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

def openSurvival (O : Set Configuration) (n t : ℝ) (ω : Path) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-n * openOccupation O t ω))

def openSurvivalLaplace (O : Set Configuration) (n : ℝ) (ω : Path) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * openSurvival O n t ω

theorem measurable_openSurvival_joint {O : Set Configuration} (hO : MeasurableSet O) (n : ℝ) :
    Measurable (fun p : ℝ × Path => openSurvival O n p.1 p.2) :=
  (Real.measurable_exp.comp (measurable_const.mul (measurable_openOccupation_joint hO))).ennreal_ofReal

theorem openSurvival_le_one (O : Set Configuration) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) (ω : Path) :
    openSurvival O n t ω ≤ 1 := by
  apply (ENNReal.ofReal_le_ofReal _).trans_eq ENNReal.ofReal_one
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (openOccupation_nonneg O t ω)

theorem measurable_openSurvivalLaplace {O : Set Configuration} (hO : MeasurableSet O) (n : ℝ) :
    Measurable (openSurvivalLaplace O n) :=
  (((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal).mul
    (measurable_openSurvival_joint hO n)).lintegral_prod_left' (μ := volume.restrict (Ici (0 : ℝ)))

theorem continuousOn_openOccupation {O : Set Configuration} (hO : MeasurableSet O)
    {t : ℝ} (ht : 0 ≤ t) (ω : Path) :
    ContinuousOn (fun s => openOccupation O s ω) (uIcc (0 : ℝ) t) := by
  have hAC := (intervalIntegrable_openOccupationRate hO ω 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  apply hAC.continuousOn.congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact openOccupation_eq_intervalIntegral hO hs.1 ω

theorem intervalIntegrable_openSurvivalRenewal {O : Set Configuration} (hO : MeasurableSet O)
    {t n : ℝ} (ht : 0 ≤ t) (ω : Path) :
    IntervalIntegrable (fun s => n * openOccupationRate Oᶜ ω s * Real.exp (-n * s) *
      Real.exp (-n * (openOccupation O t ω - openOccupation O s ω))) volume 0 t := by
  have hcont : ContinuousOn (fun s => Real.exp (-n * s) *
      Real.exp (-n * (openOccupation O t ω - openOccupation O s ω))) (uIcc (0 : ℝ) t) := by
    exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
      ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_openOccupation hO ht ω))).rexp)
  simpa only [mul_assoc] using
    ((intervalIntegrable_openOccupationRate hO.compl ω 0 t).const_mul n).mul_continuousOn hcont

/-- The finite-horizon occupation renewal, entirely as positive integrals. -/
theorem openSurvival_renewal {O : Set Configuration} (hO : MeasurableSet O)
    {t n : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n) (ω : Path)
    (halive : ∀ s ∈ Icc (0 : ℝ) t, ω.val s.toNNReal ≠ cemetery) :
    openSurvival O n t ω = ENNReal.ofReal (Real.exp (-n * t)) +
      ∫⁻ s in Icc (0 : ℝ) t,
        ENNReal.ofReal (n * openOccupationRate Oᶜ ω s * Real.exp (-n * s) *
          Real.exp (-n * (openOccupation O t ω - openOccupation O s ω))) := by
  have hR := openOccupation_survival_renewal hO ht hn ω halive
  have hnon : ∀ s, 0 ≤ n * openOccupationRate Oᶜ ω s * Real.exp (-n * s) *
      Real.exp (-n * (openOccupation O t ω - openOccupation O s ω)) := by
    intro s
    exact mul_nonneg (mul_nonneg (mul_nonneg hn (openOccupationRate_mem_Icc Oᶜ ω s).1)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have hI := intervalIntegrable_openSurvivalRenewal hO ht (n := n) ω
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc] at hR
  unfold openSurvival
  rw [hR, ENNReal.ofReal_add (Real.exp_pos _).le (integral_nonneg hnon)]
  congr 1
  exact ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp hI.1) (Eventually.of_forall hnon)

/-- Exact exponential half-line integral, retaining its rate normalization. -/
theorem lintegral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t))) = ENNReal.ofReal (1 / a) := by
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
      (Eventually.of_forall fun t => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  congr 1
  simp

theorem openSurvivalLaplace_le_one (O : Set Configuration) {n : ℝ} (hn : 0 ≤ n) (ω : Path) :
    openSurvivalLaplace O n ω ≤ 1 := by
  calc
    _ ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      apply lintegral_mono
      intro t
      exact (mul_le_mul' le_rfl (openSurvival_le_one O hn t ω)).trans_eq (mul_one _)
    _ = 1 := by simpa using lintegral_exp_neg_mul_Ici (a := 1) zero_lt_one

/-- The actual occupation-survival functional satisfies the exact bounded
renewal equation at rate `n+1`, path by path while alive. -/
theorem openSurvivalLaplace_renewal {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 ≤ n) (ω : Path) (halive : ∀ s, ω.val s ≠ cemetery) :
    openSurvivalLaplace O n ω = ENNReal.ofReal (1 / (n + 1)) +
      ∫⁻ s in Ici (0 : ℝ),
        (ENNReal.ofReal n * ENNReal.ofReal (openOccupationRate Oᶜ ω s) *
          ENNReal.ofReal (Real.exp (-(n + 1) * s))) *
            openSurvivalLaplace O n (pathShift s.toNNReal ω) := by
  let F (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-p.2)) *
    ENNReal.ofReal (n * openOccupationRate Oᶜ ω p.1 * Real.exp (-n * p.1) *
      Real.exp (-n * (openOccupation O p.2 ω - openOccupation O p.1 ω)))
  have hOcc : Measurable (fun s : ℝ => openOccupation O s ω) :=
    (measurable_openOccupation_joint hO).comp (measurable_id.prodMk measurable_const)
  have hRate : Measurable (openOccupationRate Oᶜ ω) :=
    (measurable_openOccupationRate_joint hO.compl).comp (measurable_id.prodMk measurable_const)
  have hF : Measurable F := by
    exact (Real.measurable_exp.comp measurable_snd.neg).ennreal_ofReal.mul
      ((((measurable_const.mul (hRate.comp measurable_fst)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
        (Real.measurable_exp.comp (measurable_const.mul
          ((hOcc.comp measurable_snd).sub (hOcc.comp measurable_fst))))).ennreal_ofReal)
  have hFinite (t : ℝ) (ht : 0 ≤ t) :
      ENNReal.ofReal (Real.exp (-t)) * openSurvival O n t ω =
        ENNReal.ofReal (Real.exp (-(n + 1) * t)) + ∫⁻ s in Icc (0 : ℝ) t, F (s, t) := by
    rw [openSurvival_renewal hO ht hn ω (fun s _ => halive s.toNNReal), mul_add]
    have hpart : Measurable (fun s : ℝ => ENNReal.ofReal (n * openOccupationRate Oᶜ ω s *
        Real.exp (-n * s) * Real.exp (-n * (openOccupation O t ω - openOccupation O s ω)))) :=
      (((measurable_const.mul hRate).mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub hOcc)))).ennreal_ofReal
    rw [← lintegral_const_mul _ hpart]
    congr 1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hShift (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
      F (s, s + u) =
        (ENNReal.ofReal n * ENNReal.ofReal (openOccupationRate Oᶜ ω s) *
          ENNReal.ofReal (Real.exp (-(n + 1) * s))) *
          (ENNReal.ofReal (Real.exp (-u)) * openSurvival O n u (pathShift s.toNNReal ω)) := by
    have hOshift : openOccupation O (s + u) ω - openOccupation O s ω =
        openOccupation O u (pathShift s.toNNReal ω) := by
      rw [openOccupation_add_shift hO hs hu]
      ring
    have hE : ENNReal.ofReal (Real.exp (-(s + u))) * ENNReal.ofReal (Real.exp (-n * s)) =
        ENNReal.ofReal (Real.exp (-(n + 1) * s)) * ENNReal.ofReal (Real.exp (-u)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    dsimp only [F]
    rw [hOshift, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hn (openOccupationRate_mem_Icc Oᶜ ω s).1)
      (Real.exp_pos _).le), ENNReal.ofReal_mul (mul_nonneg hn (openOccupationRate_mem_Icc Oᶜ ω s).1),
      ENNReal.ofReal_mul hn]
    unfold openSurvival
    calc
      _ = (ENNReal.ofReal n * ENNReal.ofReal (openOccupationRate Oᶜ ω s)) *
          (ENNReal.ofReal (Real.exp (-(s + u))) * ENNReal.ofReal (Real.exp (-n * s))) *
          ENNReal.ofReal (Real.exp (-n * openOccupation O u (pathShift s.toNNReal ω))) := by ac_rfl
      _ = _ := by rw [hE]; ac_rfl
  calc
    _ = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(n + 1) * t)) +
        ∫⁻ s in Icc (0 : ℝ) t, F (s, t) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hFinite t ht
    _ = ENNReal.ofReal (1 / (n + 1)) +
        ∫⁻ t in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) t, F (s, t) := by
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(n + 1) * t))) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
      rw [lintegral_add_left hm, lintegral_exp_neg_mul_Ici (by linarith : 0 < n + 1)]
    _ = ENNReal.ofReal (1 / (n + 1)) +
        ∫⁻ s in Ici (0 : ℝ), ∫⁻ u in Ici (0 : ℝ), F (s, s + u) := by
      rw [lintegral_triangle_eq_lintegral_shift hF]
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      calc
        _ = ∫⁻ u in Ici (0 : ℝ),
            (ENNReal.ofReal n * ENNReal.ofReal (openOccupationRate Oᶜ ω s) *
              ENNReal.ofReal (Real.exp (-(n + 1) * s))) *
            (ENNReal.ofReal (Real.exp (-u)) * openSurvival O n u (pathShift s.toNNReal ω)) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
          exact hShift s u hs hu
        _ = _ := lintegral_const_mul _
          (((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal.mul
            (measurable_openSurvival_joint hO n)).comp (measurable_id.prodMk measurable_const))

end
end CollisionNoncollision
