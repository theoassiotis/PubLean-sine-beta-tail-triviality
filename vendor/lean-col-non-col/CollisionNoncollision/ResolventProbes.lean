module

public import CollisionNoncollision.ResolventProbesOrder

/-! Bounded positive variational resolvents are excessive for the exact form semigroup. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem ae_formResolvent_mem_Icc {μ : Law} (hcl : Closable μ) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), formResolvent μ ha f θ ∈ Icc (0 : ℝ) a⁻¹ := by
  have h := ae_normalized_formResolvent_mem_Icc hcl ha f hf
  filter_upwards [h, Lp.coeFn_smul a (formResolvent μ ha f)] with θ hθ hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul] at hθ
  refine ⟨(mul_nonneg_iff_of_pos_left ha).mp hθ.1, ?_⟩
  rw [← one_div]
  exact (le_div_iff₀ ha).mpr (by nlinarith only [hθ.2])

theorem inner_discounted_formSemigroup_formResolvent_le {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1)
    (h : ConfigurationL2 μ) (hh : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ h θ)
    (t : ℝ≥0) :
    ⟪h, Real.exp (-a * (t : ℝ)) • formSemigroup μ t (formResolvent μ ha f)⟫ ≤
      ⟪h, formResolvent μ ha f⟫ := by
  let u := formResolvent μ ha f
  let F (s : ℝ) := Real.exp (-a * s) * ⟪h, formSemigroup μ s.toNNReal u⟫
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt F
      (-Real.exp (-a * s) * ⟪h, formSemigroup μ s.toNNReal f⟫) s := by
    have hT := hasDerivAt_formSemigroup_resolvent μ ha f hs
    have hI := (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt s hT
    change HasDerivAt (fun r : ℝ => ⟪h, formSemigroup μ r.toNNReal u⟫)
      ⟪h, formSemigroup μ s.toNNReal (a • u - f)⟫ s at hI
    have hExp := (((hasDerivAt_id s).const_mul (-a)).exp)
    have hProduct := hExp.mul hI
    convert hProduct using 1
    · rfl
    · simp only [id_eq, mul_one, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
      ring
  have hCont : Continuous F := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((innerSL ℝ h).continuous.comp ((continuous_formSemigroup_apply μ u).comp continuous_real_toNNReal))
  have hAnti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hCont.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hD s hs).deriv]
      have hT := ae_formSemigroup_mem_Icc hcl s.toNNReal f hf
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _))
        (inner_configurationL2_nonneg hh (hT.mono fun _ hθ => hθ.1))
  have hLe := hAnti (show (0 : ℝ) ∈ Ici 0 by simp) t.coe_nonneg t.coe_nonneg
  simpa only [F, Real.toNNReal_coe, mul_zero, Real.exp_zero, Real.toNNReal_zero,
    formSemigroup_zero, one_apply_eq_self, one_mul, real_inner_smul_right] using hLe

/-- Every positive bounded probe `R_a f` is `a`-excessive for the actual
constructed semigroup. The time-zero inequality is included. -/
theorem ae_discounted_formSemigroup_formResolvent_le {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Real.exp (-a * (t : ℝ)) * formSemigroup μ t (formResolvent μ ha f) θ ≤
        formResolvent μ ha f θ := by
  let u := formResolvent μ ha f
  let d := Real.exp (-a * (t : ℝ)) • formSemigroup μ t u - u
  have hNonpos := ae_nonpos_of_inner_nonpos_nonneg d (by
    intro h hh
    have hb := inner_discounted_formSemigroup_formResolvent_le hcl ha f hf h hh t
    change ⟪h, Real.exp (-a * (t : ℝ)) • formSemigroup μ t u - u⟫ ≤ 0
    rw [inner_sub_right]
    exact sub_nonpos.mpr hb)
  filter_upwards [hNonpos, Lp.coeFn_sub (Real.exp (-a * (t : ℝ)) • formSemigroup μ t u) u,
    Lp.coeFn_smul (Real.exp (-a * (t : ℝ))) (formSemigroup μ t u)] with θ hθ hd hs
  change d θ ≤ 0 at hθ
  rw [show d θ = _ from hd, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul] at hθ
  exact sub_nonpos.mp hθ

theorem ae_formSemigroup_formResolvent_le_exp_mul {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      formSemigroup μ t (formResolvent μ ha f) θ ≤
        Real.exp (a * (t : ℝ)) * formResolvent μ ha f θ := by
  filter_upwards [ae_discounted_formSemigroup_formResolvent_le hcl ha f hf t] with θ hθ
  have h := mul_le_mul_of_nonneg_left hθ (Real.exp_nonneg (a * (t : ℝ)))
  simpa only [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] using h

end

end CollisionNoncollision

end
