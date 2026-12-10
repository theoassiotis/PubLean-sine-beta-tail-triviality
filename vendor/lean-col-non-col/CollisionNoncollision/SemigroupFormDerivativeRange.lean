module

public import CollisionNoncollision.FormSemigroupGraphConvergence
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The strong semigroup derivative on the variational resolvent range. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem tendstoUniformlyOn_yosidaSemigroup_apply_of_tendsto (μ : Law) (b : ℝ≥0)
    {g : ℕ → ConfigurationL2 μ} {g' : ConfigurationL2 μ}
    (hg : Tendsto g atTop (𝓝 g')) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => yosidaSemigroup μ n t (g n))
      (fun t => formSemigroup μ t.toNNReal g') atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hN := Metric.tendsto_nhds.mp hg (ε / 2) (half_pos hε)
  have hU := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_yosidaSemigroup_apply μ b g') (ε / 2) (half_pos hε)
  filter_upwards [hN, hU] with n hn hu t ht
  have hb : t.toNNReal ≤ b := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2
  have h := hu t.toNNReal hb
  rw [Real.coe_toNNReal t ht.1] at h
  have hD : dist (yosidaSemigroup μ n t (g n)) (yosidaSemigroup μ n t g') ≤ dist (g n) g' := by
    simp only [dist_eq_norm, ← map_sub]
    exact norm_yosidaSemigroup_apply_le μ n ht.1 _
  have hTriangle := dist_triangle (formSemigroup μ t.toNNReal g')
    (yosidaSemigroup μ n t g') (yosidaSemigroup μ n t (g n))
  rw [dist_comm (yosidaSemigroup μ n t g') (yosidaSemigroup μ n t (g n))] at hTriangle
  exact hTriangle.trans_lt (by linarith)

theorem hasDerivAt_formSemigroup_resolvent (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => formSemigroup μ s.toNNReal (formResolvent μ ha f))
      (formSemigroup μ t.toNNReal (a • formResolvent μ ha f - f)) t := by
  let u := formResolvent μ ha f
  let g := a • u - f
  let b : ℝ≥0 := ⟨t + 1, by positivity⟩
  have hU := tendstoUniformlyOn_yosidaSemigroup_apply_of_tendsto μ b
    (yosidaGenerator_tendsto_formResolvent μ ha f)
  apply hasDerivAt_of_tendstoUniformlyOn (s := Ioo 0 (t + 1)) isOpen_Ioo
    (hU.mono (by intro s hs; exact ⟨hs.1.le, hs.2.le⟩))
  · exact Eventually.of_forall fun n s _ => hasDerivAt_yosidaSemigroup_apply μ n s u
  · intro s hs
    have h := tendsto_yosidaSemigroup_apply μ s.toNNReal u
    rwa [Real.coe_toNNReal s hs.1.le] at h
  · exact ⟨ht, by linarith⟩

theorem hasDerivWithinAt_formSemigroup_resolvent_zero (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    HasDerivWithinAt (fun s : ℝ => formSemigroup μ s.toNNReal (formResolvent μ ha f))
      (a • formResolvent μ ha f - f) (Ici 0) 0 := by
  let u := formResolvent μ ha f
  let g := a • u - f
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := hasDerivAt_formSemigroup_resolvent μ ha f ht
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
    (((continuous_formSemigroup_apply μ u).comp continuous_real_toNNReal).continuousAt.continuousWithinAt)
    self_mem_nhdsWithin
  have hlim : Tendsto (fun t : ℝ => formSemigroup μ t.toNNReal g) (𝓝[>] 0)
      (𝓝 (formSemigroup μ (0 : ℝ).toNNReal g)) :=
    (((continuous_formSemigroup_apply μ g).comp continuous_real_toNNReal).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simp only [Real.toNNReal_zero, formSemigroup_zero, one_apply_eq_self] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hD t ht).deriv.symm

end

end CollisionNoncollision

end
