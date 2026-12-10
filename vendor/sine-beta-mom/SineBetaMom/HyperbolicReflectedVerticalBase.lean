module

public import SineBetaMom.HyperbolicEndpointLikelihoodUniform
public import SineBetaMom.HyperbolicReflectedRotationStep
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

/-- Normalized horizontal distance from the rotation endpoint. -/
noncomputable def hyperbolicReflectedSourceRotationArgument (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  (q - X t ω) / hyperbolicEndpointSourceHeight P δ t ω

/-- Left-end coefficients of the reflected orthogonal map on the uniform mesh. -/
noncomputable def hyperbolicReflectedSourceRotationCos (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ T : ℝ) (n j : ℕ) (ω : P.Sample) : ℝ :=
  hyperbolicRotationCos (hyperbolicReflectedSourceRotationArgument P X q δ
    (phaseEulerUniformGrid 0 T n j) ω)

noncomputable def hyperbolicReflectedSourceRotationSin (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ T : ℝ) (n j : ℕ) (ω : P.Sample) : ℝ :=
  hyperbolicRotationSin (hyperbolicReflectedSourceRotationArgument P X q δ
    (phaseEulerUniformGrid 0 T n j) ω)

theorem measurable_hyperbolicReflectedSourceRotationArgument_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (ht : 0 ≤ t) (q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : @Measurable P.Sample ℝ (noisePast P t) _ (X t)) :
    @Measurable P.Sample ℝ (noisePast P t) _
      (hyperbolicReflectedSourceRotationArgument P X q δ t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  unfold hyperbolicReflectedSourceRotationArgument
  exact (measurable_const.sub hX).div (measurable_hyperbolicEndpointSourceHeight_past δ ht h0)

theorem measurable_hyperbolicReflectedSourceRotationCos_past
    {P : PhaseModel} (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (q δ : ℝ) (n j : ℕ) :
    @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n j)) _
      (hyperbolicReflectedSourceRotationCos P X q δ T n j) := by
  let t := phaseEulerUniformGrid 0 T n j
  have ht : 0 ≤ t := by dsimp [t, phaseEulerUniformGrid]; positivity
  let _ : MeasurableSpace P.Sample := noisePast P t
  have hu := measurable_hyperbolicReflectedSourceRotationArgument_past ht q δ h0 (hX t ht)
  unfold hyperbolicReflectedSourceRotationCos hyperbolicRotationCos
  exact (measurable_const.sub (hu.pow_const (2 : ℕ))).div
    (measurable_const.add (hu.pow_const (2 : ℕ)))

theorem measurable_hyperbolicReflectedSourceRotationSin_past
    {P : PhaseModel} (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (q δ : ℝ) (n j : ℕ) :
    @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n j)) _
      (hyperbolicReflectedSourceRotationSin P X q δ T n j) := by
  let t := phaseEulerUniformGrid 0 T n j
  have ht : 0 ≤ t := by dsimp [t, phaseEulerUniformGrid]; positivity
  let _ : MeasurableSpace P.Sample := noisePast P t
  have hu := measurable_hyperbolicReflectedSourceRotationArgument_past ht q δ h0 (hX t ht)
  unfold hyperbolicReflectedSourceRotationSin hyperbolicRotationSin
  exact (measurable_const.mul hu).div (measurable_const.add (hu.pow_const (2 : ℕ)))

theorem hyperbolicReflectedSourceRotationCos_sq_add_sin_sq (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ T : ℝ) (n j : ℕ) (ω : P.Sample) :
    hyperbolicReflectedSourceRotationCos P X q δ T n j ω ^ 2 +
      hyperbolicReflectedSourceRotationSin P X q δ T n j ω ^ 2 = 1 :=
  hyperbolicRotationCos_sq_add_sin_sq _

/-- The logarithmic vertical driver extracted from the reflected height. -/
noncomputable def hyperbolicReflectedSourceVerticalDriver (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  Real.log (hyperbolicReflectedRotationY q (X t ω)
    (hyperbolicEndpointSourceHeight P δ t ω)) - (δ+1/2)*t

theorem measurable_hyperbolicReflectedSourceVerticalDriver {P : PhaseModel}
    (hP : IsBrownianNoise P) {X : ℝ → P.Sample → ℝ} {t : ℝ}
    (hX : Measurable (X t)) (q δ : ℝ) :
    Measurable (hyperbolicReflectedSourceVerticalDriver P X q δ t) := by
  have hY : Measurable (hyperbolicEndpointSourceHeight P δ t) :=
    Real.continuous_exp.measurable.comp ((hP.1 t).snd.sub measurable_const)
  unfold hyperbolicReflectedSourceVerticalDriver hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
  apply Measurable.sub _ measurable_const
  apply Real.measurable_log.comp
  fun_prop

theorem continuousOn_hyperbolicReflectedSourceVerticalDriver
    {P : PhaseModel} {X : ℝ → P.Sample → ℝ} {T : ℝ} {ω : P.Sample}
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hB : Continuous (fun t => P.noise t ω)) (q δ : ℝ) :
    ContinuousOn (fun t => hyperbolicReflectedSourceVerticalDriver P X q δ t ω) (Icc 0 T) := by
  let Y (t : ℝ) := hyperbolicEndpointSourceHeight P δ t ω
  let R (t : ℝ) := hyperbolicEndpointRadiusSq q (X t ω) (Y t)
  let Y' (t : ℝ) := hyperbolicReflectedRotationY q (X t ω) (Y t)
  have hY : Continuous Y := by
    unfold Y hyperbolicEndpointSourceHeight
    exact Real.continuous_exp.comp (hB.snd.sub (continuous_const.mul continuous_id))
  have hR : ContinuousOn R (Icc 0 T) :=
    ((continuousOn_const.sub hX).pow 2).add (hY.continuousOn.pow 2)
  have hY' : ContinuousOn Y' (Icc 0 T) :=
    (continuousOn_const.mul hY.continuousOn).div hR
      (fun t _ => (hyperbolicEndpointRadiusSq_pos q (X t ω) (Real.exp_pos _)).ne')
  exact (hY'.log (fun t _ => (hyperbolicReflectedRotationY_pos q (X t ω) (Real.exp_pos _)).ne')).sub
    (continuousOn_const.mul continuousOn_id)

/-- The normalized log likelihood splits into the two logarithmic heights
with the exact Li–Valkó exponents. -/
theorem log_hyperbolicEndpointWeight_normalized_eq_reflected {q δ x y : ℝ} (hy : 0 < y) :
    Real.log (hyperbolicEndpointWeight q δ x y / hyperbolicEndpointWeight q δ 0 1) =
      (δ+1)*Real.log (hyperbolicReflectedRotationY q x y) + δ*Real.log y := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  have hQ : 0 < q^2+1 := by positivity
  have hLog (a b : ℝ) (hb : 0 < b) :
      Real.log (hyperbolicEndpointWeight q δ a b) =
        (2*δ+1)*Real.log b - (δ+1)*Real.log (hyperbolicEndpointRadiusSq q a b) := by
    unfold hyperbolicEndpointWeight
    have hRb := hyperbolicEndpointRadiusSq_pos q a hb
    rw [Real.log_div (Real.rpow_pos_of_pos hb _).ne' (Real.rpow_pos_of_pos hRb _).ne',
      Real.log_rpow hb, Real.log_rpow hRb]
  have hBase : hyperbolicEndpointRadiusSq q 0 1 = q^2+1 := by
    norm_num [hyperbolicEndpointRadiusSq]
  rw [Real.log_div (hyperbolicEndpointWeight_pos q δ x hy).ne'
      (hyperbolicEndpointWeight_pos q δ 0 zero_lt_one).ne',
    hLog x y hy, hLog 0 1 zero_lt_one, hBase, Real.log_one, mul_zero, zero_sub]
  unfold hyperbolicReflectedRotationY
  rw [Real.log_div (mul_pos hQ hy).ne' hR.ne', Real.log_mul hQ.ne' hy.ne']
  ring

end SineBetaMom

end
