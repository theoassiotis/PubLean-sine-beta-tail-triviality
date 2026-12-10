module

public import SineBetaMom.HyperbolicReflectedRotationHorizontalMesh
public import SineBetaMom.BrownianTiltPathGrid
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace SineBetaMom

theorem hyperbolicReflectedSourceHeight_pos (P : PhaseModel) (X : ℝ → P.Sample → ℝ)
    (q δ t : ℝ) (ω : P.Sample) : 0 < hyperbolicReflectedSourceHeight P X q δ t ω :=
  hyperbolicReflectedRotationY_pos q _ (hyperbolicEndpointSourceHeight_pos P δ t ω)

theorem measurable_hyperbolicReflectedSourceHeight_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (ht : 0 ≤ t) (q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : @Measurable P.Sample ℝ (noisePast P t) _ (X t)) :
    @Measurable P.Sample ℝ (noisePast P t) _ (hyperbolicReflectedSourceHeight P X q δ t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  have hY := measurable_hyperbolicEndpointSourceHeight_past δ ht h0
  unfold hyperbolicReflectedSourceHeight hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
  fun_prop

theorem measurable_hyperbolicReflectedSourceHorizontal_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (ht : 0 ≤ t) (q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : @Measurable P.Sample ℝ (noisePast P t) _ (X t)) :
    @Measurable P.Sample ℝ (noisePast P t) _ (hyperbolicReflectedSourceHorizontal P X q δ t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  have hY := measurable_hyperbolicEndpointSourceHeight_past δ ht h0
  unfold hyperbolicReflectedSourceHorizontal hyperbolicReflectedRotationX hyperbolicEndpointRadiusSq
  fun_prop

theorem continuous_hyperbolicEndpointSourceHeight {P : PhaseModel} {ω : P.Sample}
    (hB : Continuous (fun t => P.noise t ω)) (δ : ℝ) :
    Continuous (fun t => hyperbolicEndpointSourceHeight P δ t ω) := by
  unfold hyperbolicEndpointSourceHeight
  exact Real.continuous_exp.comp (hB.snd.sub (continuous_const.mul continuous_id))

theorem continuousOn_hyperbolicReflectedSourceHeight {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {ω : P.Sample} {T : ℝ} (q δ : ℝ)
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T)) (hB : Continuous (fun t => P.noise t ω)) :
    ContinuousOn (fun t => hyperbolicReflectedSourceHeight P X q δ t ω) (Icc 0 T) := by
  let Y (t : ℝ) := hyperbolicEndpointSourceHeight P δ t ω
  have hY : ContinuousOn Y (Icc 0 T) := (continuous_hyperbolicEndpointSourceHeight hB δ).continuousOn
  have hRadius : ContinuousOn (fun t => hyperbolicEndpointRadiusSq q (X t ω) (Y t)) (Icc 0 T) :=
    ((continuousOn_const.sub hX).pow 2).add (hY.pow 2)
  have hNZ (t : ℝ) : hyperbolicEndpointRadiusSq q (X t ω) (Y t) ≠ 0 :=
    (hyperbolicEndpointRadiusSq_pos q _ (hyperbolicEndpointSourceHeight_pos P δ t ω)).ne'
  exact (continuousOn_const.mul hY).div hRadius fun t _ => hNZ t

theorem continuousOn_hyperbolicReflectedSourceHorizontal {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {ω : P.Sample} {T : ℝ} (q δ : ℝ)
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T)) (hB : Continuous (fun t => P.noise t ω)) :
    ContinuousOn (fun t => hyperbolicReflectedSourceHorizontal P X q δ t ω) (Icc 0 T) := by
  let Y (t : ℝ) := hyperbolicEndpointSourceHeight P δ t ω
  have hY : ContinuousOn Y (Icc 0 T) := (continuous_hyperbolicEndpointSourceHeight hB δ).continuousOn
  have hRadius : ContinuousOn (fun t => hyperbolicEndpointRadiusSq q (X t ω) (Y t)) (Icc 0 T) :=
    ((continuousOn_const.sub hX).pow 2).add (hY.pow 2)
  have hNZ (t : ℝ) : hyperbolicEndpointRadiusSq q (X t ω) (Y t) ≠ 0 :=
    (hyperbolicEndpointRadiusSq_pos q _ (hyperbolicEndpointSourceHeight_pos P δ t ω)).ne'
  exact continuousOn_const.sub
    ((continuousOn_const.mul (continuousOn_const.sub hX)).div hRadius fun t _ => hNZ t)

theorem hyperbolicReflectedSourceHorizontal_zero {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {ω : P.Sample} (q δ : ℝ)
    (hP0 : P.noise 0 ω = (0,0)) (hX0 : X 0 ω = 0) :
    hyperbolicReflectedSourceHorizontal P X q δ 0 ω = 0 := by
  have hA : 0 < q^2+1 := by positivity
  unfold hyperbolicReflectedSourceHorizontal hyperbolicEndpointSourceHeight hyperbolicReflectedRotationX
    hyperbolicEndpointRadiusSq
  simp only [hP0,hX0,sub_zero,mul_zero,Real.exp_zero,one_pow]
  field_simp
  ring

/-- A bounded raw-past planar coefficient for the reflected horizontal driver.
The interval of interest is nonnegative; a zero coefficient extends it to
the full raw noise domain. -/
noncomputable def hyperbolicReflectedSourceHorizontalCoeff (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  if 0 ≤ t then
    let u := hyperbolicReflectedSourceDisplacement P X q δ t ω
    (hyperbolicRotationCos u,hyperbolicRotationSin u)
  else (0,0)

theorem measurable_hyperbolicReflectedSourceHorizontalCoeff_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} (t q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : ∀ a ≥ 0, @Measurable P.Sample ℝ (noisePast P a) _ (X a)) :
    @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _
      (hyperbolicReflectedSourceHorizontalCoeff P X q δ t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  by_cases ht : 0 ≤ t
  · let u := hyperbolicReflectedSourceDisplacement P X q δ t
    have hu : Measurable u := measurable_hyperbolicReflectedSourceDisplacement_past ht q δ h0 (hX t ht)
    have hEq : hyperbolicReflectedSourceHorizontalCoeff P X q δ t =
        (fun ω => (hyperbolicRotationCos (u ω),hyperbolicRotationSin (u ω))) := by
      funext ω
      simp only [hyperbolicReflectedSourceHorizontalCoeff,ite_eq_left ht,u]
    rw [hEq]
    exact (continuous_hyperbolicRotationCos.measurable.comp hu).prodMk
        (continuous_hyperbolicRotationSin.measurable.comp hu)
  · have hEq : hyperbolicReflectedSourceHorizontalCoeff P X q δ t = fun _ => (0,0) := by
      funext ω
      simp only [hyperbolicReflectedSourceHorizontalCoeff,ite_eq_right ht]
    rw [hEq]
    exact measurable_const

theorem norm_hyperbolicReflectedSourceHorizontalCoeff_le (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) :
    ‖hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω‖ ≤ 1 := by
  by_cases ht : 0 ≤ t
  · let u := hyperbolicReflectedSourceDisplacement P X q δ t ω
    have hs : |hyperbolicRotationSin u| ≤ 1 := by
      apply abs_le.mpr
      have h := hyperbolicRotationCos_sq_add_sin_sq u
      constructor <;> nlinarith [sq_nonneg (hyperbolicRotationCos u)]
    simp only [hyperbolicReflectedSourceHorizontalCoeff,ite_eq_left ht,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (abs_hyperbolicRotationCos_le u) hs
  · simp [hyperbolicReflectedSourceHorizontalCoeff, ht]

theorem continuousOn_hyperbolicReflectedSourceHorizontalCoeff {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {ω : P.Sample} {T : ℝ} (q δ : ℝ)
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T)) (hB : Continuous (fun t => P.noise t ω)) :
    ContinuousOn (fun t => hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω) (Icc 0 T) := by
  let Y (t : ℝ) := hyperbolicEndpointSourceHeight P δ t ω
  let u (t : ℝ) := hyperbolicReflectedSourceDisplacement P X q δ t ω
  have hY : ContinuousOn Y (Icc 0 T) := (continuous_hyperbolicEndpointSourceHeight hB δ).continuousOn
  have hu : ContinuousOn u (Icc 0 T) := (continuousOn_const.sub hX).div hY fun t _ =>
    (hyperbolicEndpointSourceHeight_pos P δ t ω).ne'
  apply ((continuous_hyperbolicRotationCos.comp_continuousOn hu).prodMk
    (continuous_hyperbolicRotationSin.comp_continuousOn hu)).congr
  intro t ht
  simp only [hyperbolicReflectedSourceHorizontalCoeff,ite_eq_left ht.1,u,Function.comp_apply]

theorem hyperbolicReflectedSourceGaussianStep_fst {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} (q δ : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (ω : P.Sample) :
    (hyperbolicReflectedSourceGaussianStep P X q δ t s ω).1 =
      (hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).1 * (noiseIncrement P t s ω).1 +
      (hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).2 * (noiseIncrement P t s ω).2 -
        (s-t)*(δ*(hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).2) := by
  let A := hyperbolicRotationCos (hyperbolicReflectedSourceDisplacement P X q δ t ω)
  let B := hyperbolicRotationSin (hyperbolicReflectedSourceDisplacement P X q δ t ω)
  let Z := noiseIncrement P t s ω
  let E := hyperbolicEndpointThetaX q δ (X t ω) (hyperbolicEndpointSourceHeight P δ t ω)
  let F := hyperbolicEndpointThetaY q δ (X t ω) (hyperbolicEndpointSourceHeight P δ t ω)
  have hθ : A*E+B*F = δ*B := hyperbolicRotation_horizontal_compensation
    (hyperbolicEndpointSourceHeight_pos P δ t ω)
  simp only [hyperbolicReflectedSourceGaussianStep,hyperbolicReflectedSourceHorizontalCoeff,ite_eq_left ht,
    brownianPlanarOrthogonal,gaussianRecenter,hyperbolicEndpointSourceShift,hyperbolicEndpointShift,ite_true,
    Real.coe_toNNReal _ (sub_nonneg.mpr hts)]
  change A*(Z.1-(s-t)*E) - B* -(Z.2-(s-t)*F) = A*Z.1+B*Z.2-(s-t)*(δ*B)
  linear_combination (-(s-t))*hθ

end SineBetaMom

end
