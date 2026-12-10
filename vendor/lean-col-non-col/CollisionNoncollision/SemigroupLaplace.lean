module

public import CollisionNoncollision.FormSemigroup
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Laplace identification of the limiting semigroup with the exact
variational resolvent. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology NNReal

noncomputable section

private theorem continuous_yosidaSemigroup_apply (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) :
    Continuous (fun t : ℝ => yosidaSemigroup μ n t f) :=
  (ContinuousLinearMap.apply ℝ (ConfigurationL2 μ) f).continuous.comp (continuous_yosidaSemigroup μ n)

private theorem integrableOn_discounted_yosida (μ : Law) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) • yosidaSemigroup μ n t f) (Ioi 0) := by
  have hb := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖f‖
  refine hb.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (continuous_yosidaSemigroup_apply μ n f)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_yosidaSemigroup_apply_le μ n ht.le f) (Real.exp_nonneg _)

private theorem tendsto_discounted_yosida_zero (μ : Law) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    Tendsto (fun t : ℝ => Real.exp (-a * t) • yosidaSemigroup μ n t f) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).mpr tendsto_id)
  have hd := he.mul_const ‖f‖
  simp only [zero_mul] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_yosidaSemigroup_apply_le μ n ht f) (Real.exp_nonneg _)

private theorem integral_discounted_yosida_generator (μ : Law) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) •
      yosidaSemigroup μ n t (a • f - yosidaGenerator μ n f)) = f := by
  let g := yosidaGenerator μ n f - a • f
  have hder (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ => Real.exp (-a * s) • yosidaSemigroup μ n s f)
        (Real.exp (-a * t) • yosidaSemigroup μ n t g) t := by
    have harg : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa [id_eq] using (hasDerivAt_id t).const_mul (-a)
    have hh := harg.exp.smul (hasDerivAt_yosidaSemigroup_apply μ n t f)
    convert hh using 1
    rw [show g = yosidaGenerator μ n f - a • f from rfl, map_sub, map_smul, smul_sub]
    module
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hder
    (integrableOn_discounted_yosida μ n ha g) (tendsto_discounted_yosida_zero μ n ha f)
  simp only [mul_zero, Real.exp_zero, one_smul, yosidaSemigroup_zero, one_apply_eq_self, zero_sub] at hh
  have he : (fun t : ℝ => Real.exp (-a * t) • yosidaSemigroup μ n t (a • f - yosidaGenerator μ n f)) =
      fun t : ℝ => -(Real.exp (-a * t) • yosidaSemigroup μ n t g) := by
    funext t
    rw [show a • f - yosidaGenerator μ n f = -g from (neg_sub _ _).symm, map_neg, smul_neg]
  rw [he, integral_neg, hh, neg_neg]

private theorem tendsto_yosida_apply_of_tendsto (μ : Law) (t : ℝ≥0)
    {g : ℕ → ConfigurationL2 μ} {f : ConfigurationL2 μ}
    (hg : Tendsto g atTop (𝓝 f)) :
    Tendsto (fun n => yosidaSemigroup μ n t (g n)) atTop (𝓝 (formSemigroup μ t f)) := by
  have hd : Tendsto (fun n => yosidaSemigroup μ n t (g n - f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_yosidaSemigroup_apply_le μ n t.coe_nonneg _) ?_
    simpa only [sub_self, norm_zero] using (hg.sub (tendsto_const_nhds (x := f))).norm
  have hh := hd.add (tendsto_yosidaSemigroup_apply μ t f)
  simpa only [zero_add, map_sub, sub_add_cancel] using hh

/-- The strong semigroup has precisely the original form's variational resolvent. -/
theorem integral_discounted_formSemigroup_eq_formResolvent (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    (∫ t in Ici (0 : ℝ), Real.exp (-a * t) • formSemigroup μ t.toNNReal f) =
      formResolvent μ ha f := by
  let u := formResolvent μ ha f
  let g (n : ℕ) := a • u - yosidaGenerator μ n u
  have hg : Tendsto g atTop (𝓝 f) := by
    have hh := (tendsto_const_nhds (x := a • u)).sub (yosidaGenerator_tendsto_formResolvent μ ha f)
    rw [sub_sub_cancel] at hh
    exact hh
  obtain ⟨M, hM⟩ := (hg.cauchySeq.isBounded_range).exists_norm_le
  have hm (n : ℕ) : ‖g n‖ ≤ M := hM _ (mem_range_self n)
  rw [integral_Ici_eq_integral_Ioi]
  have hlim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (F := fun n t => Real.exp (-a * t) • yosidaSemigroup μ n t (g n))
    (f := fun t => Real.exp (-a * t) • formSemigroup μ t.toNNReal f)
    (bound := fun t : ℝ => Real.exp (-a * t) * M)
    (fun n => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_yosidaSemigroup_apply μ n (g n))).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const M)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((norm_yosidaSemigroup_apply_le μ n ht.le _).trans (hm n))
        (Real.exp_nonneg _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hh := (tendsto_yosida_apply_of_tendsto μ t.toNNReal hg).const_smul (Real.exp (-a * t))
      rwa [Real.coe_toNNReal t ht.le] at hh)
  have he (n : ℕ) : (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • yosidaSemigroup μ n t (g n)) = u :=
    integral_discounted_yosida_generator μ n ha u
  refine tendsto_nhds_unique hlim ?_
  simp_rw [he]
  exact tendsto_const_nhds

end

end CollisionNoncollision

end
