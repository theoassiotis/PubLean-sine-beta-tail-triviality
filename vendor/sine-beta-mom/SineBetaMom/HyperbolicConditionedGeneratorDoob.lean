module

public import SineBetaMom.HyperbolicConditionedGenerator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaMom

/-- The horizontal drift after conditioning the real-tilt diffusion on a
finite real endpoint. -/
noncomputable def hyperbolicConditionedDriftX (q δ x y : ℝ) : ℝ :=
  2 * (δ + 1) * y^2 * (q - x) / hyperbolicEndpointRadiusSq q x y

/-- The vertical drift after conditioning the real-tilt diffusion on a
finite real endpoint. -/
noncomputable def hyperbolicConditionedDriftY (q δ x y : ℝ) : ℝ :=
  (δ + 1) * y * ((q - x)^2 - y^2) / hyperbolicEndpointRadiusSq q x y

/-- The differential expression obtained by conjugating the original generator
by its positive endpoint weight. -/
noncomputable def hyperbolicEndpointDoobGenerator
    (q δ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  hyperbolicDiffusionGenerator δ (fun u v => hyperbolicEndpointWeight q δ u v * f u v) x y /
    hyperbolicEndpointWeight q δ x y

/-- The second-order differential expression with the two explicit
real-endpoint drifts. -/
noncomputable def hyperbolicConditionedDiffusionGenerator
    (q δ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (y^2 / 2) * (deriv (deriv (fun u => f u y)) x + deriv (deriv (f x)) y) +
    hyperbolicConditionedDriftX q δ x y * deriv (fun u => f u y) x +
    hyperbolicConditionedDriftY q δ x y * deriv (f x) y

private theorem deriv_deriv_mul_of_differentiable_nhds {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ f u)
    (hg : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ g u)
    (hf₂ : DifferentiableAt ℝ (deriv f) x)
    (hg₂ : DifferentiableAt ℝ (deriv g) x) :
    deriv (deriv (fun u => f u * g u)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hEq : deriv (fun u => f u * g u) =ᶠ[𝓝 x] fun u => deriv f u * g u + f u * deriv g u := by
    filter_upwards [hf, hg] with u hu hv
    exact deriv_fun_mul hu hv
  have hLeft := hf₂.hasDerivAt.fun_mul hg.self_of_nhds.hasDerivAt
  have hRight := hf.self_of_nhds.hasDerivAt.fun_mul hg₂.hasDerivAt
  exact (((hLeft.fun_add hRight).congr_of_eventuallyEq hEq).deriv.trans (by ring))

/-- The real-endpoint Doob transform agrees with the diffusion generator
having the two literal drift coefficients in (72). -/
theorem hyperbolicEndpointDoobGenerator_eq_conditioned
    {q δ x y : ℝ} {f : ℝ → ℝ → ℝ} (hy : 0 < y)
    (hfx : ContDiffAt ℝ 2 (fun u => f u y) x) (hfy : ContDiffAt ℝ 2 (f x) y) :
    hyperbolicEndpointDoobGenerator q δ f x y = hyperbolicConditionedDiffusionGenerator q δ f x y := by
  let h := hyperbolicEndpointWeight q δ
  have hHarm := hyperbolicDiffusionGenerator_endpointWeight_eq_zero (q := q) (δ := δ) (x := x) hy
  have hx : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun v => h v y) u :=
    Eventually.of_forall fun u => (hasDerivAt_hyperbolicEndpointWeight_x
      (q := q) (δ := δ) (x := u) hy).differentiableAt
  have hg : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ (h x) u := by
    filter_upwards [eventually_gt_nhds hy] with u hu
    exact (hasDerivAt_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x) hu).differentiableAt
  have hfx₁ : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun v => f v y) u :=
    (hfx.eventually (by simp)).mono fun _ hu => hu.differentiableAt (by simp)
  have hfy₁ : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ (f x) u :=
    (hfy.eventually (by simp)).mono fun _ hu => hu.differentiableAt (by simp)
  have hfx₂ : DifferentiableAt ℝ (deriv (fun v => f v y)) x :=
    (hfx.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hfy₂ : DifferentiableAt ℝ (deriv (f x)) y :=
    (hfy.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hxx := deriv_deriv_mul_of_differentiable_nhds hx hfx₁
    (hasDerivAt_deriv_hyperbolicEndpointWeight_xx (q := q) (δ := δ) (x := x) hy).differentiableAt hfx₂
  have hyy := deriv_deriv_mul_of_differentiable_nhds hg hfy₁
    (hasDerivAt_deriv_hyperbolicEndpointWeight_yy (q := q) (δ := δ) (x := x) hy).differentiableAt hfy₂
  have hYFirst := deriv_fun_mul hg.self_of_nhds hfy₁.self_of_nhds
  have hDriftX : y^2 * hyperbolicEndpointLogSlopeX q δ x y = hyperbolicConditionedDriftX q δ x y := by
    unfold hyperbolicEndpointLogSlopeX hyperbolicConditionedDriftX
    ring
  have hDriftY : y^2 * hyperbolicEndpointLogSlopeY q δ x y - δ * y = hyperbolicConditionedDriftY q δ x y := by
    unfold hyperbolicEndpointLogSlopeY hyperbolicConditionedDriftY
    field_simp [hy.ne', (hyperbolicEndpointRadiusSq_pos q x hy).ne']
    unfold hyperbolicEndpointRadiusSq
    ring
  have hProduct :
      hyperbolicDiffusionGenerator δ (fun u v => h u v * f u v) x y =
        hyperbolicDiffusionGenerator δ h x y * f x y +
        h x y * hyperbolicConditionedDiffusionGenerator q δ f x y := by
    unfold hyperbolicDiffusionGenerator hyperbolicConditionedDiffusionGenerator
    rw [hxx, hyy, hYFirst, ← hDriftX, ← hDriftY]
    rw [(hasDerivAt_hyperbolicEndpointWeight_x (q := q) (δ := δ) (x := x) hy).deriv,
      (hasDerivAt_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x) hy).deriv]
    ring
  unfold hyperbolicEndpointDoobGenerator
  rw [hProduct, hHarm, zero_mul, zero_add]
  exact mul_div_cancel_left₀ _ (hyperbolicEndpointWeight_pos q δ x hy).ne'

end SineBetaMom

end
