module

public import CollisionNoncollision.MarkovResolvent
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Strong convergence of the normalized variational resolvents, for
construction of the semigroup by resolvent approximations. -/

@[expose] public section

namespace CollisionNoncollision

open Filter
open scoped Topology

noncomputable section

def normalizedResolventSequence (μ : Law) (n : ℕ) :
    ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ :=
  ((n : ℝ) + 1) • formResolvent μ (by positivity : 0 < (n : ℝ) + 1)

theorem norm_normalizedResolventSequence_apply_le (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) :
    ‖normalizedResolventSequence μ n f‖ ≤ ‖f‖ := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  change ‖a • formResolvent μ ha f‖ ≤ ‖f‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ ≤ a * ((a : ℝ)⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left
      ((formResolvent μ ha).le_opNorm f |>.trans
        (mul_le_mul_of_nonneg_right (formResolvent_norm_le μ ha) (norm_nonneg f))) ha.le
    _ = ‖f‖ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem normalizedResolventSequence_tendsto_on_range (μ : Law) (g : ConfigurationL2 μ) :
    Tendsto (fun n => normalizedResolventSequence μ n (formResolvent μ zero_lt_one g))
      atTop (𝓝 (formResolvent μ zero_lt_one g)) := by
  let f := formResolvent μ zero_lt_one g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsmall : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖g‖)) atTop (𝓝 0) := by
    simpa only [one_div, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖f‖ + ‖g‖)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ => norm_nonneg _)
  apply Eventually.of_forall
  intro n
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let R := formResolvent μ ha
  have hRes : R g - f = (1 - a) • R f := formResolvent_sub_apply μ ha zero_lt_one g
  have he : a • R f - f = R f - R g := by
    calc
      _ = R f - f - (1 - a) • R f := by module
      _ = _ := by rw [← hRes]; abel
  change ‖a • R f - f‖ ≤ a⁻¹ * (‖f‖ + ‖g‖)
  rw [he, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    ((R.le_opNorm f).trans (mul_le_mul_of_nonneg_right (formResolvent_norm_le μ ha) (norm_nonneg _)))
    ((R.le_opNorm g).trans (mul_le_mul_of_nonneg_right (formResolvent_norm_le μ ha) (norm_nonneg _))))

/-- Normalized resolvents converge strongly to the identity on the whole
configuration L², using the dense range and the sharp contraction bound. -/
theorem normalizedResolventSequence_tendsto_apply (μ : Law) (f : ConfigurationL2 μ) :
    Tendsto (fun n => normalizedResolventSequence μ n f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (formResolvent_denseRange μ zero_lt_one f) (ε / 3) (by positivity)
  obtain ⟨g, rfl⟩ := hy
  have hh := Metric.tendsto_nhds.mp (normalizedResolventSequence_tendsto_on_range μ g)
    (ε / 3) (by positivity)
  filter_upwards [hh] with n hn
  have hb : dist (normalizedResolventSequence μ n f)
      (normalizedResolventSequence μ n (formResolvent μ zero_lt_one g)) ≤
        dist f (formResolvent μ zero_lt_one g) := by
    simp only [dist_eq_norm, ← map_sub]
    exact norm_normalizedResolventSequence_apply_le μ n _
  have ht₁ := dist_triangle (normalizedResolventSequence μ n f)
    (normalizedResolventSequence μ n (formResolvent μ zero_lt_one g)) (formResolvent μ zero_lt_one g)
  have ht₂ := dist_triangle (normalizedResolventSequence μ n f) (formResolvent μ zero_lt_one g) f
  rw [dist_comm (formResolvent μ zero_lt_one g) f] at ht₂
  linarith

end

end CollisionNoncollision

end
