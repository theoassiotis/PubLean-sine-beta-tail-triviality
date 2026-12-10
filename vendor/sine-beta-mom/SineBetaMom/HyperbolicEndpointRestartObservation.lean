module

public import SineBetaMom.HyperbolicEndpointRestartBrownian

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

theorem measurable_hyperbolicClock_path (c : ℝ) (t : ℝ≥0) :
    Measurable (fun b : OneSidedRealPath => hyperbolicClock c (extendOneSidedPath b) (t:ℝ)) := by
  have hF : Measurable (fun a : OneSidedRealPath × ℝ =>
      (hyperbolicHeight c (extendOneSidedPath a.1) a.2)^2) :=
    (Real.continuous_exp.measurable.comp
      (measurable_extendOneSidedPath_joint.sub (measurable_snd.const_mul c))).pow_const 2
  simp only [hyperbolicClock, intervalIntegral.integral_of_le t.coe_nonneg]
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ)))).measurable

theorem measurable_hyperbolicHeight_path (c : ℝ) (t : ℝ) :
    Measurable (fun b : OneSidedRealPath => hyperbolicHeight c (extendOneSidedPath b) t) :=
  Real.continuous_exp.measurable.comp
    (((ContinuousMap.measurable_eval t.toNNReal).sub_const (c*t)))

/-- The finite clock only observes the original vertical path up to the
current time. -/
theorem hyperbolicClock_of_oneSidedBrownianStop (c : ℝ) (t : ℝ≥0) (b : OneSidedRealPath) :
    hyperbolicClock c (extendOneSidedPath (oneSidedBrownianStop t b)) (t:ℝ) =
      hyperbolicClock c (extendOneSidedPath b) (t:ℝ) := by
  simp only [hyperbolicClock, intervalIntegral.integral_of_le t.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hut : u.toNNReal ≤ t := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hu.2
  unfold hyperbolicHeight extendOneSidedPath
  simp only [oneSidedBrownianStop_apply, min_eq_left hut]

theorem hyperbolicHeight_of_oneSidedBrownianStop (c : ℝ) (t : ℝ≥0) (b : OneSidedRealPath) :
    hyperbolicHeight c (extendOneSidedPath (oneSidedBrownianStop t b)) (t:ℝ) =
      hyperbolicHeight c (extendOneSidedPath b) (t:ℝ) := by
  simp [hyperbolicHeight, extendOneSidedPath]

/-- Full past observation at Brownian time `t`. It contains the vertical
Brownian driver through `t` and the horizontal Brownian driver through
the finite variance clock. -/
noncomputable def hyperbolicEndpointPast (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : OneSidedRealPath × OneSidedRealPath :=
  (oneSidedBrownianStop t p.1,
   oneSidedBrownianStop (hyperbolicClock c (extendOneSidedPath p.1) (t:ℝ)).toNNReal p.2)

theorem measurable_hyperbolicEndpointPast (c : ℝ) (t : ℝ≥0) :
    Measurable (hyperbolicEndpointPast c t) := by
  exact ((measurable_oneSidedBrownianStop t).comp measurable_fst).prodMk
    (measurable_oneSidedBrownianStop_joint.comp ((continuous_real_toNNReal.measurable.comp
      ((measurable_hyperbolicClock_path c t).comp measurable_fst)).prodMk measurable_snd))

/-- Center the endpoint at the current horizontal position and rescale
by the current positive height. -/
noncomputable def hyperbolicEndpointInnovation (c : ℝ) (t : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  (p.2 (hyperbolicTotalClock c (extendOneSidedPath p.1)).toNNReal -
    p.2 (hyperbolicClock c (extendOneSidedPath p.1) (t:ℝ)).toNNReal) /
      hyperbolicHeight c (extendOneSidedPath p.1) (t:ℝ)

theorem measurable_hyperbolicEndpointInnovation (c : ℝ) (t : ℝ≥0) :
    Measurable (hyperbolicEndpointInnovation c t) := by
  have hEval (a : OneSidedRealPath → ℝ) (ha : Measurable a) :
      Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.2 (a p.1).toNNReal) :=
    (continuous_eval (X := ℝ≥0) (Y := ℝ)).measurable.comp
      (measurable_snd.prodMk (continuous_real_toNNReal.measurable.comp (ha.comp measurable_fst)))
  exact ((hEval _ (measurable_hyperbolicTotalClock_path c)).sub
    (hEval _ (measurable_hyperbolicClock_path c t))).div
      ((measurable_hyperbolicHeight_path c (t:ℝ)).comp measurable_fst)

private theorem hyperbolicRestartVariance_eq {c : ℝ} {t : ℝ≥0} {b : OneSidedRealPath}
    (h0 : 0 ≤ hyperbolicClock c (extendOneSidedPath b) (t:ℝ))
    (hLe : hyperbolicClock c (extendOneSidedPath b) (t:ℝ) < hyperbolicTotalClock c (extendOneSidedPath b))
    (hSplit : hyperbolicTotalClock c (extendOneSidedPath b) - hyperbolicClock c (extendOneSidedPath b) (t:ℝ) =
      (hyperbolicHeight c (extendOneSidedPath b) (t:ℝ))^2 *
        hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b))) :
    (NNReal.mk ((hyperbolicHeight c (extendOneSidedPath b) (t:ℝ))⁻¹ ^ 2) (sq_nonneg _)) *
      ((hyperbolicTotalClock c (extendOneSidedPath b)).toNNReal -
        (hyperbolicClock c (extendOneSidedPath b) (t:ℝ)).toNNReal) =
      (hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b))).toNNReal := by
  have hY : 0 < hyperbolicHeight c (extendOneSidedPath b) (t:ℝ) := Real.exp_pos _
  have hR : 0 ≤ hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b)) :=
    not_lt.mp fun h => (sub_pos.mpr hLe).not_gt (hSplit ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos hY) h)
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_sub (Real.toNNReal_mono hLe.le),
    Real.coe_toNNReal _ (h0.trans hLe.le), Real.coe_toNNReal _ h0, Real.coe_toNNReal _ hR, hSplit]
  change (hyperbolicHeight c (extendOneSidedPath b) (t:ℝ))⁻¹ ^ 2 * _ = _
  field_simp

/-- Conditional on the whole vertical path, the standardized endpoint
innovation is independent of the stopped horizontal path. Its exact
variance is the total clock of the restarted vertical driver. -/
theorem ae_hasLaw_hyperbolicEndpointRestart_given_vertical {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μB)
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    {c : ℝ} (hc : 0 < c) (t : ℝ≥0) :
    ∀ᵐ b ∂μB, HasLaw
      (fun w => (oneSidedBrownianStop (hyperbolicClock c (extendOneSidedPath b) (t:ℝ)).toNNReal w,
        hyperbolicEndpointInnovation c t (b,w)))
      ((μW.map (oneSidedBrownianStop (hyperbolicClock c (extendOneSidedPath b) (t:ℝ)).toNNReal)).prod
        (gaussianReal 0 (hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b))).toNNReal)) μW := by
  filter_upwards [ae_hyperbolicEndpointRestartClock hB hc] with b hB'
  obtain ⟨h0, hLe, hSplit⟩ := hB'.2 t
  let a : ℝ≥0 := (hyperbolicClock c (extendOneSidedPath b) (t:ℝ)).toNNReal
  let d : ℝ≥0 := (hyperbolicTotalClock c (extendOneSidedPath b)).toNNReal
  let y : ℝ := hyperbolicHeight c (extendOneSidedPath b) (t:ℝ)
  let v : ℝ≥0 := (hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b))).toNNReal
  let F (z : ℝ) := y⁻¹*z
  let m := μW.map (oneSidedBrownianStop a)
  have hLaw := hasLaw_oneSidedBrownianStop_increment hW (Real.toNNReal_mono hLe.le)
  have hF : Measurable F := measurable_id.const_mul _
  have hFV : (gaussianReal 0 (d-a)).map F = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact hyperbolicRestartVariance_eq h0 hLe hSplit
  have hMap : HasLaw (Prod.map (id : OneSidedRealPath → OneSidedRealPath) F)
      (m.prod (gaussianReal 0 v)) (m.prod (gaussianReal 0 (d-a))) := by
    refine ⟨(measurable_id.prodMap hF).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map m (gaussianReal 0 (d-a)) measurable_id hF, Measure.map_id, hFV]
  have hComp := hMap.comp hLaw
  simpa only [Function.comp_def, Prod.map_apply, id_eq, F, a, d, y, hyperbolicEndpointInnovation,
    div_eq_mul_inv, mul_comm] using hComp

end SineBetaMom

end
