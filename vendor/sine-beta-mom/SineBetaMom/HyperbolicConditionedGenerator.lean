module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaMom

/-- Squared Euclidean distance from the upper half-plane point to the
specified boundary point. -/
def hyperbolicEndpointRadiusSq (q x y : ℝ) : ℝ :=
  (q-x)^2 + y^2

theorem hyperbolicEndpointRadiusSq_pos (q x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < hyperbolicEndpointRadiusSq q x y := by
  unfold hyperbolicEndpointRadiusSq
  positivity

/-- The endpoint density at a fixed real boundary point up to its positive
normalizing constant, for the real tilt in Li–Valkó (28). -/
noncomputable def hyperbolicEndpointWeight (q δ x y : ℝ) : ℝ :=
  y^(2*δ+1) / (hyperbolicEndpointRadiusSq q x y)^(δ+1)

theorem hyperbolicEndpointWeight_pos (q δ x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < hyperbolicEndpointWeight q δ x y :=
  div_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos (hyperbolicEndpointRadiusSq_pos q x hy) _)

/-- The endpoint weight is jointly twice continuously differentiable on the
upper half-plane. -/
theorem contDiffAt_hyperbolicEndpointWeight {q δ x y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => hyperbolicEndpointWeight q δ p.1 p.2) (x,y) := by
  have hY : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (x,y) := contDiffAt_snd
  have hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => hyperbolicEndpointRadiusSq q p.1 p.2) (x,y) := by
    unfold hyperbolicEndpointRadiusSq
    fun_prop
  have hPos := hyperbolicEndpointRadiusSq_pos q x hy
  exact (hY.rpow_const_of_ne (p := 2*δ+1) hy.ne').div (hR.rpow_const_of_ne (p := δ+1) hPos.ne')
    (Real.rpow_pos_of_pos hPos (δ+1)).ne'

/-- The spatial logarithmic derivative of the real-endpoint weight. -/
noncomputable def hyperbolicEndpointLogSlopeX (q δ x y : ℝ) : ℝ :=
  2*(δ+1)*(q-x) / hyperbolicEndpointRadiusSq q x y

/-- The height logarithmic derivative of the real-endpoint weight. -/
noncomputable def hyperbolicEndpointLogSlopeY (q δ x y : ℝ) : ℝ :=
  (2*δ+1)/y - 2*(δ+1)*y / hyperbolicEndpointRadiusSq q x y

theorem hasDerivAt_hyperbolicEndpointRadiusSq_x (q x y : ℝ) :
    HasDerivAt (fun u => hyperbolicEndpointRadiusSq q u y) (-2*(q-x)) x := by
  have hD : HasDerivAt (fun u => q-u) (-1) x := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      (hasDerivAt_const x q).sub (hasDerivAt_id x)
  refine ((hD.pow 2).add_const (y^2)).congr_deriv ?_
  ring

theorem hasDerivAt_hyperbolicEndpointRadiusSq_y (q x y : ℝ) :
    HasDerivAt (hyperbolicEndpointRadiusSq q x) (2*y) y := by
  refine (((hasDerivAt_id y).pow 2).const_add ((q-x)^2)).congr_deriv ?_
  simp only [id_eq]
  ring

theorem hasDerivAt_hyperbolicEndpointWeight_x {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => hyperbolicEndpointWeight q δ u y)
      (hyperbolicEndpointWeight q δ x y * hyperbolicEndpointLogSlopeX q δ x y) x := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  have hPow := Real.rpow_pos_of_pos hR (δ+1)
  have h := (hasDerivAt_const x (y^(2*δ+1))).fun_div
    ((hasDerivAt_hyperbolicEndpointRadiusSq_x q x y).rpow_const
      (p := δ+1) (Or.inl hR.ne')) hPow.ne'
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  unfold hyperbolicEndpointWeight hyperbolicEndpointLogSlopeX
  field_simp [hR.ne', hPow.ne']
  ring

theorem hasDerivAt_hyperbolicEndpointWeight_y {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (hyperbolicEndpointWeight q δ x)
      (hyperbolicEndpointWeight q δ x y * hyperbolicEndpointLogSlopeY q δ x y) y := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  have hPow := Real.rpow_pos_of_pos hR (δ+1)
  have h := ((hasDerivAt_id y).rpow_const (p := 2*δ+1) (Or.inl hy.ne')).fun_div
    ((hasDerivAt_hyperbolicEndpointRadiusSq_y q x y).rpow_const
      (p := δ+1) (Or.inl hR.ne')) hPow.ne'
  refine h.congr_deriv ?_
  simp only [id_eq]
  rw [Real.rpow_sub_one hR.ne', Real.rpow_sub_one hy.ne']
  unfold hyperbolicEndpointWeight hyperbolicEndpointLogSlopeY
  field_simp [hR.ne', hPow.ne', hy.ne']

private theorem hasDerivAt_hyperbolicEndpointLogSlopeX_x {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => hyperbolicEndpointLogSlopeX q δ u y)
      (2*(δ+1)*((q-x)^2-y^2) / (hyperbolicEndpointRadiusSq q x y)^2) x := by
  have hD : HasDerivAt (fun u => q-u) (-1) x := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      (hasDerivAt_const x q).sub (hasDerivAt_id x)
  refine ((hD.const_mul (2*(δ+1))).fun_div (hasDerivAt_hyperbolicEndpointRadiusSq_x q x y)
    (hyperbolicEndpointRadiusSq_pos q x hy).ne').congr_deriv ?_
  unfold hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_hyperbolicEndpointLogSlopeY_y {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (hyperbolicEndpointLogSlopeY q δ x)
      (-(2*δ+1)/y^2 - 2*(δ+1)*((q-x)^2-y^2) / (hyperbolicEndpointRadiusSq q x y)^2) y := by
  have h₁ := (hasDerivAt_const y (2*δ+1)).fun_div (hasDerivAt_id y) hy.ne'
  have h₂ := ((hasDerivAt_id y).const_mul (2*(δ+1))).fun_div
    (hasDerivAt_hyperbolicEndpointRadiusSq_y q x y) (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  refine (h₁.sub h₂).congr_deriv ?_
  simp only [id_eq]
  unfold hyperbolicEndpointRadiusSq
  ring

theorem hasDerivAt_deriv_hyperbolicEndpointWeight_xx {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun u => hyperbolicEndpointWeight q δ u y))
      (hyperbolicEndpointWeight q δ x y * ((hyperbolicEndpointLogSlopeX q δ x y)^2 +
        2*(δ+1)*((q-x)^2-y^2) / (hyperbolicEndpointRadiusSq q x y)^2)) x := by
  have h := (hasDerivAt_hyperbolicEndpointWeight_x (q := q) (δ := δ) (x := x) hy).mul
    (hasDerivAt_hyperbolicEndpointLogSlopeX_x (q := q) (δ := δ) (x := x) hy)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun u => (hasDerivAt_hyperbolicEndpointWeight_x (q := q) (δ := δ) (x := u) hy).deriv

theorem hasDerivAt_deriv_hyperbolicEndpointWeight_yy {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (hyperbolicEndpointWeight q δ x))
      (hyperbolicEndpointWeight q δ x y * ((hyperbolicEndpointLogSlopeY q δ x y)^2 -
        (2*δ+1)/y^2 - 2*(δ+1)*((q-x)^2-y^2) / (hyperbolicEndpointRadiusSq q x y)^2)) y := by
  have h := (hasDerivAt_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x) hy).mul
    (hasDerivAt_hyperbolicEndpointLogSlopeY_y (q := q) (δ := δ) (x := x) hy)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with u hu
  exact (hasDerivAt_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x) hu).deriv

/-- The differential expression of the real-tilt upper-half-plane generator
in Brownian time. The two derivative slices are in ordinary real coordinates. -/
noncomputable def hyperbolicDiffusionGenerator (δ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (y^2/2) * (deriv (deriv (fun u => f u y)) x + deriv (deriv (f x)) y) -
    δ*y*deriv (f x) y

/-- The positive endpoint weight is harmonic for the real-tilt generator on
the upper half-plane. This is an identity of differential expressions. -/
theorem hyperbolicDiffusionGenerator_endpointWeight_eq_zero {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicDiffusionGenerator δ (hyperbolicEndpointWeight q δ) x y = 0 := by
  unfold hyperbolicDiffusionGenerator
  rw [(hasDerivAt_deriv_hyperbolicEndpointWeight_xx (q := q) (δ := δ) (x := x) hy).deriv,
    (hasDerivAt_deriv_hyperbolicEndpointWeight_yy (q := q) (δ := δ) (x := x) hy).deriv,
    (hasDerivAt_hyperbolicEndpointWeight_y (q := q) (δ := δ) (x := x) hy).deriv]
  unfold hyperbolicEndpointLogSlopeX hyperbolicEndpointLogSlopeY
  field_simp [(hyperbolicEndpointRadiusSq_pos q x hy).ne', hy.ne']
  unfold hyperbolicEndpointRadiusSq
  ring

end SineBetaMom

end
