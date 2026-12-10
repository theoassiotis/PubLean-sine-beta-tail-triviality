module

public import CollisionNoncollision.FormSemigroupGraphConvergence

/-! Uniform bounds on the weak semigroup difference quotient in the exact energy graph. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem neg_inner_yosidaGenerator_eq_gradient (μ : Law) (n : ℕ)
    {u : ConfigurationL2 μ} {du : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ) (g : ConfigurationL2 μ) :
    -⟪u, yosidaGenerator μ n g⟫ = ⟪du, normalizedResolventGradient μ n g⟫ := by
  have h := normalizedResolventGradient_variational μ n g hu
  change -⟪u, ((n : ℝ) + 1) • (normalizedResolventSequence μ n g - g)⟫ = _
  rw [real_inner_smul_right, inner_sub_right]
  have h₁ := real_inner_comm u (normalizedResolventSequence μ n g)
  have h₂ := real_inner_comm u g
  have h₃ := real_inner_comm (F := EnergyHilbert μ) du (normalizedResolventGradient μ n g)
  nlinarith only [h, h₁, h₂, h₃]

theorem norm_inner_yosidaGenerator_semigroup_le {μ : Law} (hcl : Closable μ)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {u v : ConfigurationL2 μ} {du dv : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ)
    (hv : (v, dv) ∈ closedEnergyHilbertGraph μ) :
    ‖⟪u, yosidaSemigroup μ n s (yosidaGenerator μ n v)⟫‖ ≤ ‖du‖ * ‖dv‖ := by
  have hComm := congrArg (fun T : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ => T v)
    (yosidaGenerator_commute_yosidaSemigroup μ n n s).eq
  change yosidaGenerator μ n (yosidaSemigroup μ n s v) =
    yosidaSemigroup μ n s (yosidaGenerator μ n v) at hComm
  rw [← hComm, ← norm_neg, neg_inner_yosidaGenerator_eq_gradient μ n hu]
  obtain ⟨w, hw, hn⟩ := yosidaSemigroup_graph_norm_le μ n hs hv
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_normalizedResolventGradient_le hcl n hw).trans hn) (norm_nonneg du))

theorem norm_inner_sub_yosidaSemigroup_le {μ : Law} (hcl : Closable μ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {u v : ConfigurationL2 μ} {du dv : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ)
    (hv : (v, dv) ∈ closedEnergyHilbertGraph μ) :
    ‖⟪u, v - yosidaSemigroup μ n t v⟫‖ ≤ (‖du‖ * ‖dv‖) * t := by
  let F (s : ℝ) := ⟪u, v - yosidaSemigroup μ n s v⟫
  have hD (s : ℝ) : HasDerivAt F (-⟪u, yosidaSemigroup μ n s (yosidaGenerator μ n v)⟫) s := by
    have h := (hasDerivAt_const s u).inner ℝ
      ((hasDerivAt_const s v).sub (hasDerivAt_yosidaSemigroup_apply μ n s v))
    convert h using 1
    simp only [zero_sub, inner_neg_right, inner_zero_left, add_zero]
  have hBound (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖-⟪u, yosidaSemigroup μ n s (yosidaGenerator μ n v)⟫‖ ≤ ‖du‖ * ‖dv‖ := by
    rw [norm_neg]
    exact norm_inner_yosidaGenerator_semigroup_le hcl n hs.1 hu hv
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hD s).hasDerivWithinAt) (fun s hs => hBound s ⟨hs.1, hs.2.le⟩) t (right_mem_Icc.mpr ht)
  simpa only [F, yosidaSemigroup_zero, one_apply_eq_self, sub_self, inner_zero_right, sub_zero] using h

theorem norm_inner_sub_formSemigroup_le {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {u v : ConfigurationL2 μ} {du dv : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ)
    (hv : (v, dv) ∈ closedEnergyHilbertGraph μ) :
    ‖⟪u, v - formSemigroup μ t v⟫‖ ≤ (‖du‖ * ‖dv‖) * (t : ℝ) := by
  have hlim : Tendsto (fun n => ‖⟪u, v - yosidaSemigroup μ n t v⟫‖) atTop
      (𝓝 ‖⟪u, v - formSemigroup μ t v⟫‖) :=
    ((tendsto_const_nhds (x := u)).inner
      ((tendsto_const_nhds (x := v)).sub (tendsto_yosidaSemigroup_apply μ t v))).norm
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    norm_inner_sub_yosidaSemigroup_le hcl n t.coe_nonneg hu hv)

theorem norm_formSemigroup_weak_quotient_le {μ : Law} (hcl : Closable μ)
    {t : ℝ} (ht : 0 < t)
    {u v : ConfigurationL2 μ} {du dv : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ)
    (hv : (v, dv) ∈ closedEnergyHilbertGraph μ) :
    ‖⟪u, v - formSemigroup μ t.toNNReal v⟫ / t‖ ≤ ‖du‖ * ‖dv‖ := by
  rw [norm_div, Real.norm_eq_abs t, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  have h := norm_inner_sub_formSemigroup_le hcl t.toNNReal hu hv
  rwa [Real.coe_toNNReal t ht.le] at h

end

end CollisionNoncollision

end
