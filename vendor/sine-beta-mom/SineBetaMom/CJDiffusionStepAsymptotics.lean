module

public import SineBetaMom.CJDiffusionStepMoments
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

private theorem tendsto_of_cjInverseShapeFormula {f g : ℝ → ℝ} {v : ℝ}
    (hg : ContinuousAt g 0) (h0 : g 0 = v) (hE : ∀ s > 4, f s = g s⁻¹) :
    Tendsto f atTop (𝓝 v) := by
  have h := hg.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [h0] at h
  exact h.congr' ((eventually_gt_atTop (4:ℝ)).mono fun s hs => (hE s hs).symm)

private theorem add_mul_inv_eq_div {s b : ℝ} (hs : 0 < s) :
    1+b*s⁻¹ = (s+b)/s := by field_simp [hs.ne']

private theorem cjNormalizedShapeFactor {s c b d : ℝ} (hs : 0 < s) :
    (c+b*s⁻¹)/(1+d*s⁻¹) = (c*s+b)/(s+d) := by
  rw [add_mul_inv_eq_div hs]
  have h : c+b*s⁻¹ = (c*s+b)/s := by field_simp [hs.ne']
  rw [h, div_div_div_cancel_right₀ hs.ne']

theorem tendsto_scaled_cjDiffusionStep_vertical {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*(∫ p, p.1-1 ∂cjDiffusionStepLaw s d)) atTop (𝓝 (-d)) := by
  let g (u : ℝ) := -d/(1+d*u)
  apply tendsto_of_cjInverseShapeFormula (g := g)
  · dsimp only [g]
    fun_prop (disch := norm_num)
  · simp [g]
  · intro s hs
    rw [integral_cjDiffusionStep_vertical hs hd]
    dsimp [g]
    have h0 : 0 < s := by linarith
    rw [add_mul_inv_eq_div h0]
    field_simp [h0.ne', show s+d≠0 by linarith]

theorem tendsto_scaled_cjDiffusionStep_vertical_sq {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*(∫ p, (p.1-1)^(2:ℕ) ∂cjDiffusionStepLaw s d)) atTop (𝓝 2) := by
  let g (u : ℝ) := (2+(d^2-d)*u)/((1+d*u)*(1+(d-1)*u))
  apply tendsto_of_cjInverseShapeFormula (g := g)
  · dsimp only [g]
    fun_prop (disch := norm_num)
  · simp [g]
  · intro s hs
    rw [integral_cjDiffusionStep_vertical_sq hs hd]
    dsimp [g]
    have h0 : 0 < s := by linarith
    rw [add_mul_inv_eq_div h0, add_mul_inv_eq_div h0]
    field_simp [h0.ne', show s+d≠0 by linarith, show s+(d-1)≠0 by linarith, show s+d-1≠0 by linarith]
    ring

set_option maxHeartbeats 600000 in
theorem tendsto_scaled_cjDiffusionStep_vertical_four {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*(∫ p, (p.1-1)^(4:ℕ) ∂cjDiffusionStepLaw s d)) atTop (𝓝 0) := by
  let g (u : ℝ) := (12*u+(12*d^2-60*d+84)*u^2+(d^4-6*d^3+11*d^2-6*d)*u^3)/
      ((1+d*u)*(1+(d-1)*u)*(1+(d-2)*u)*(1+(d-3)*u))
  apply tendsto_of_cjInverseShapeFormula (g := g)
  · dsimp only [g]
    fun_prop (disch := norm_num)
  · simp [g]
  · intro s hs
    rw [integral_cjDiffusionStep_vertical_four hs hd]
    dsimp [g]
    have h0 : 0 < s := by linarith
    rw [add_mul_inv_eq_div h0, add_mul_inv_eq_div h0, add_mul_inv_eq_div h0, add_mul_inv_eq_div h0]
    field_simp [h0.ne', show s+d≠0 by linarith, show s+(d-1)≠0 by linarith, show s+(d-2)≠0 by linarith,
      show s+(d-3)≠0 by linarith, show s+d-1≠0 by linarith, show s+d-2≠0 by linarith, show s+d-3≠0 by linarith]
    ring

private noncomputable def cjNormalizedRawMomentFactor (d i u : ℝ) : ℝ := (1+i*u)/(1+(d-i)*u)

private theorem continuousAt_cjNormalizedRawMomentFactor (d i : ℝ) :
    ContinuousAt (cjNormalizedRawMomentFactor d i) 0 := by
  unfold cjNormalizedRawMomentFactor
  fun_prop (disch := norm_num)

private theorem cjNormalizedRawMomentFactor_inv {s d : ℝ} (hs : 0 < s) (i : ℝ) :
    cjNormalizedRawMomentFactor d i s⁻¹ = (s+i)/(s+d-i) := by
  unfold cjNormalizedRawMomentFactor
  rw [cjNormalizedShapeFactor hs, one_mul, show s+(d-i)=s+d-i by ring]

theorem tendsto_scaled_cjDiffusionStep_horizontal_sq {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*(∫ p, ((p.1+1)*p.2)^(2:ℕ) ∂cjDiffusionStepLaw s d)) atTop (𝓝 2) := by
  let f := cjNormalizedRawMomentFactor d
  let g (u : ℝ) := (f 0 u*f 1 u+2*f 0 u+1)/(2+(d-1)*u)
  apply tendsto_of_cjInverseShapeFormula (g := g)
  · dsimp only [g]
    have h0 := continuousAt_cjNormalizedRawMomentFactor d 0
    have h1 := continuousAt_cjNormalizedRawMomentFactor d 1
    unfold f
    fun_prop (disch := norm_num)
  · norm_num [g,f,cjNormalizedRawMomentFactor]
  · intro s hs
    rw [integral_cjDiffusionStep_horizontal_sq hs hd]
    dsimp [g,f]
    have h0 : 0 < s := by linarith
    rw [cjNormalizedRawMomentFactor_inv h0, cjNormalizedRawMomentFactor_inv h0]
    simp only [add_zero, sub_zero]
    rw [show 2+(d-1)*s⁻¹ = (2*s+d-1)/s by field_simp [h0.ne']; ring]
    field_simp [h0.ne', show 2*s+d-1≠0 by linarith, show s+d≠0 by linarith, show s+d-1≠0 by linarith]
    <;> ring

set_option maxHeartbeats 600000 in
theorem tendsto_scaled_cjDiffusionStep_horizontal_four {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*(∫ p, ((p.1+1)*p.2)^(4:ℕ) ∂cjDiffusionStepLaw s d)) atTop (𝓝 0) := by
  let f := cjNormalizedRawMomentFactor d
  let g (u : ℝ) := (f 0 u*f 1 u*f 2 u*f 3 u+4*(f 0 u*f 1 u*f 2 u)+6*(f 0 u*f 1 u)+4*f 0 u+1)*
      (3*u/((2+(d-1)*u)*(2+(d-3)*u)))
  apply tendsto_of_cjInverseShapeFormula (g := g)
  · dsimp only [g]
    have h0 := continuousAt_cjNormalizedRawMomentFactor d 0
    have h1 := continuousAt_cjNormalizedRawMomentFactor d 1
    have h2 := continuousAt_cjNormalizedRawMomentFactor d 2
    have h3 := continuousAt_cjNormalizedRawMomentFactor d 3
    unfold f
    fun_prop (disch := norm_num)
  · norm_num [g,f,cjNormalizedRawMomentFactor]
  · intro s hs
    rw [integral_cjDiffusionStep_horizontal_four hs hd]
    dsimp [g,f]
    have h0 : 0 < s := by linarith
    simp_rw [cjNormalizedRawMomentFactor_inv h0]
    simp only [add_zero, sub_zero]
    rw [show 2+(d-1)*s⁻¹ = (2*s+d-1)/s by field_simp [h0.ne']; ring,
      show 2+(d-3)*s⁻¹ = (2*s+d-3)/s by field_simp [h0.ne']; ring]
    have h := show 3*s⁻¹/(((2*s+d-1)/s)*((2*s+d-3)/s)) =
      s*(3/((2*s+d-1)*(2*s+d-3))) by
      field_simp [h0.ne', show 2*s+d-1≠0 by linarith, show 2*s+d-3≠0 by linarith]
    rw [h]
    ring

end SineBetaMom

end
