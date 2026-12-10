module

public import CollisionNoncollision.YosidaConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The strongly continuous Markov semigroup obtained from the bounded approximants.
Here Markov refers to positivity, unit-interval preservation and conservativity
on L². Construction of a path kernel is a separate step. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

private theorem dist_yosidaSemigroup_apply_le (μ : Law) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f g : ConfigurationL2 μ) :
    dist (yosidaSemigroup μ n t f) (yosidaSemigroup μ n t g) ≤ dist f g := by
  simp only [dist_eq_norm, ← map_sub]
  exact norm_yosidaSemigroup_apply_le μ n ht _

private theorem uniform_cauchy_yosidaSemigroup_apply (μ : Law) (f : ConfigurationL2 μ)
    {b : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t : ℝ≥0, t ≤ b →
      dist (yosidaSemigroup μ m t f) (yosidaSemigroup μ n t f) < ε := by
  obtain ⟨y, hy, hf⟩ := Metric.mem_closure_iff.mp
    (formResolvent_denseRange μ zero_lt_one f) (ε / 4) (by positivity)
  obtain ⟨g, rfl⟩ := hy
  let u := formResolvent μ zero_lt_one g
  change dist f u < ε / 4 at hf
  have hgen := (yosidaGenerator_tendsto_formResolvent μ zero_lt_one g).cauchySeq
  let d : ℝ := (b : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hgen (ε / (4 * d)) (by positivity)
  refine ⟨N, fun n hn' m hm t ht => ?_⟩
  let S (j : ℕ) := yosidaSemigroup μ j (t : ℝ)
  have hD : dist (S m u) (S n u) ≤
      dist (yosidaGenerator μ m u) (yosidaGenerator μ n u) * (t : ℝ) := by
    simpa only [dist_eq_norm] using norm_yosidaSemigroup_sub_le μ n m t.coe_nonneg u
  have hsmall : dist (S m u) (S n u) < ε / 4 := by
    refine lt_of_le_of_lt (hD.trans (mul_le_mul_of_nonneg_left
      ((show (t : ℝ) ≤ (b : ℝ) from ht).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg)) ?_
    have hs := mul_lt_mul_of_pos_right (hn m hm n hn') hd
    have he : ε / (4 * d) * d = ε / 4 := by field_simp
    simpa only [he] using hs
  have h₁ := dist_yosidaSemigroup_apply_le μ m t.coe_nonneg f u
  have h₂ := dist_yosidaSemigroup_apply_le μ n t.coe_nonneg u f
  rw [dist_comm u f] at h₂
  have h₃ := dist_triangle (S m f) (S m u) (S n f)
  have h₄ := dist_triangle (S m u) (S n u) (S n f)
  change dist (S m f) (S m u) ≤ dist f u at h₁
  change dist (S n u) (S n f) ≤ dist f u at h₂
  change dist (S m f) (S n f) < ε
  linarith

theorem cauchySeq_yosidaSemigroup_apply (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    CauchySeq (fun n => yosidaSemigroup μ n t f) := by
  refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
  obtain ⟨N, hn⟩ := uniform_cauchy_yosidaSemigroup_apply μ f (b := t) hε
  exact ⟨N, fun n hn' m hm => hn m hm n hn' t le_rfl⟩

def formSemigroupValue (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) : ConfigurationL2 μ :=
  (cauchySeq_tendsto_of_complete (cauchySeq_yosidaSemigroup_apply μ t f)).choose

private theorem tendsto_yosidaSemigroupValue (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    Tendsto (fun n => yosidaSemigroup μ n t f) atTop (𝓝 (formSemigroupValue μ t f)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_yosidaSemigroup_apply μ t f)).choose_spec

private theorem norm_formSemigroupValue_le (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    ‖formSemigroupValue μ t f‖ ≤ ‖f‖ :=
  le_of_tendsto' (tendsto_yosidaSemigroupValue μ t f).norm
    (fun n => norm_yosidaSemigroup_apply_le μ n t.coe_nonneg f)

/-- The conservative contraction semigroup associated with the variational
resolvent, on the exact configuration reference L². -/
def formSemigroup (μ : Law) (t : ℝ≥0) : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ := by
  let T : ConfigurationL2 μ →ₗ[ℝ] ConfigurationL2 μ :=
    { toFun := formSemigroupValue μ t
      map_add' := fun f g => by
        apply tendsto_nhds_unique (tendsto_yosidaSemigroupValue μ t (f + g))
        simpa only [map_add] using
          (tendsto_yosidaSemigroupValue μ t f).add (tendsto_yosidaSemigroupValue μ t g)
      map_smul' := fun a f => by
        apply tendsto_nhds_unique (tendsto_yosidaSemigroupValue μ t (a • f))
        simpa only [map_smul, RingHom.id_apply] using
          (tendsto_yosidaSemigroupValue μ t f).const_smul a }
  exact T.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact norm_formSemigroupValue_le μ t f)

theorem tendsto_yosidaSemigroup_apply (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    Tendsto (fun n => yosidaSemigroup μ n t f) atTop (𝓝 (formSemigroup μ t f)) :=
  tendsto_yosidaSemigroupValue μ t f

theorem norm_formSemigroup_apply_le (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    ‖formSemigroup μ t f‖ ≤ ‖f‖ := norm_formSemigroupValue_le μ t f

theorem tendstoUniformlyOn_yosidaSemigroup_apply (μ : Law) (b : ℝ≥0) (f : ConfigurationL2 μ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) => yosidaSemigroup μ n t f)
      (fun t => formSemigroup μ t f) atTop (Iic b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hn⟩ := uniform_cauchy_yosidaSemigroup_apply μ f (b := b) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn' t ht
  have hlim := (tendsto_yosidaSemigroup_apply μ t f).dist
    (tendsto_const_nhds (x := yosidaSemigroup μ n (t : ℝ) f))
  exact lt_of_le_of_lt
    (le_of_tendsto hlim ((eventually_ge_atTop N).mono fun m hm => (hn n hn' m hm t ht).le))
    (half_lt_self hε)

theorem continuous_formSemigroup_apply (μ : Law) (f : ConfigurationL2 μ) :
    Continuous (fun t : ℝ≥0 => formSemigroup μ t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc (b : ℝ≥0) : ContinuousOn (fun s : ℝ≥0 => formSemigroup μ s f) (Iic b) := by
    apply (tendstoUniformlyOn_yosidaSemigroup_apply μ b f).continuousOn
    have h (n : ℕ) : Continuous (fun s : ℝ≥0 => yosidaSemigroup μ n s f) :=
      (ContinuousLinearMap.apply ℝ (ConfigurationL2 μ) f).continuous.comp
        ((continuous_yosidaSemigroup μ n).comp NNReal.continuous_coe)
    exact (Eventually.of_forall (f := atTop) (fun n => (h n).continuousOn)).frequently
  refine (hc (t + 1)).continuousAt ?_
  exact mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one)) Iio_subset_Iic_self

theorem formSemigroup_zero (μ : Law) : formSemigroup μ 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  refine tendsto_nhds_unique (tendsto_yosidaSemigroup_apply μ 0 f) ?_
  simpa only [NNReal.coe_zero, yosidaSemigroup_zero] using tendsto_const_nhds

theorem formSemigroup_add (μ : Law) (s t : ℝ≥0) :
    formSemigroup μ (s + t) = formSemigroup μ s * formSemigroup μ t := by
  apply ContinuousLinearMap.ext
  intro f
  let T (n : ℕ) := yosidaSemigroup μ n (s : ℝ)
  let g (n : ℕ) := yosidaSemigroup μ n (t : ℝ) f
  let g' := formSemigroup μ t f
  have ht := tendsto_yosidaSemigroup_apply μ t f
  have hs := tendsto_yosidaSemigroup_apply μ s g'
  have h : Tendsto (fun n => T n (g n)) atTop (𝓝 (formSemigroup μ s g')) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
      Metric.tendsto_nhds.mp hs _ (half_pos hε)] with n h₁ h₂
    refine (dist_triangle (T n (g n)) (T n g') (formSemigroup μ s g')).trans_lt ?_
    have h₃ := dist_yosidaSemigroup_apply_le μ n s.coe_nonneg (g n) g'
    change dist (g n) g' < ε / 2 at h₁
    change dist (T n g') (formSemigroup μ s g') < ε / 2 at h₂
    change dist (T n (g n)) (T n g') ≤ dist (g n) g' at h₃
    linarith
  apply tendsto_nhds_unique (tendsto_yosidaSemigroup_apply μ (s + t) f)
  simp only [NNReal.coe_add, yosidaSemigroup_add]
  exact h

theorem ae_formSemigroup_mem_Icc {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), formSemigroup μ t f θ ∈ Icc (0 : ℝ) 1 :=
  ae_mem_unitInterval_of_L2_limit (tendsto_yosidaSemigroup_apply μ t f)
    (fun n => ae_yosidaSemigroup_mem_Icc hcl n t.coe_nonneg f hf)

theorem formSemigroup_constant (μ : Law) (t : ℝ≥0) (c : ℝ) :
    formSemigroup μ t (constantL2 μ c) = constantL2 μ c := by
  refine tendsto_nhds_unique (tendsto_yosidaSemigroup_apply μ t (constantL2 μ c)) ?_
  simp only [yosidaSemigroup_constant]
  exact tendsto_const_nhds

theorem formSemigroup_isSymmetric (μ : Law) (t : ℝ≥0) : (formSemigroup μ t).IsSymmetric := by
  intro f g
  have hleft : Continuous (fun x : ConfigurationL2 μ => ⟪x, g⟫) := continuous_id.inner continuous_const
  have hright : Continuous (fun x : ConfigurationL2 μ => ⟪f, x⟫) := continuous_const.inner continuous_id
  have h₁ := (hleft.tendsto _).comp
    (tendsto_yosidaSemigroup_apply μ t f)
  have h₂ := (hright.tendsto _).comp
    (tendsto_yosidaSemigroup_apply μ t g)
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (Eventually.of_forall fun n => yosidaSemigroup_isSymmetric μ n t f g)

end

end CollisionNoncollision

end
