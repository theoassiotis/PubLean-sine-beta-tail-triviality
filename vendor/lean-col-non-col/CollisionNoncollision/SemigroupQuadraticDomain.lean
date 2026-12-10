module

public import CollisionNoncollision.SemigroupFormDerivative
public import CollisionNoncollision.SemigroupLaplace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! The original closed quadratic domain is exactly the domain of finite
small-time semigroup energy, including the converse needed by the tail verifier. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

private theorem integral_time_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-a * t)) = a⁻¹ ^ 2 := by
  have hΓ : Real.Gamma 2 = 1 := by simp
  calc
    (∫ t : ℝ in Ioi 0, t * Real.exp (-a * t)) =
        ∫ t : ℝ in Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-(a * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change t * Real.exp (-a * t) = t ^ ((2 : ℝ) - 1) * Real.exp (-(a * t))
      have hone : (2 : ℝ) - 1 = (1 : ℝ) := by norm_num
      rw [hone, Real.rpow_one, neg_mul]
    _ = (1 / a) ^ (2 : ℝ) * Real.Gamma 2 :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha
    _ = a⁻¹ ^ 2 := by
      rw [hΓ, mul_one, one_div]
      exact Real.rpow_natCast _ 2

set_option backward.isDefEq.respectTransparency false in
private theorem energyHilbert_inner_self_eq_norm_sq {μ : Law} (d : EnergyHilbert μ) :
    ⟪d, d⟫ = ‖d‖ ^ 2 :=
  real_inner_self_eq_norm_sq (F := EnergyHilbert μ) d

private theorem integrableOn_time_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-a * t)) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) zero_lt_one ha

private theorem integrableOn_discounted_formSemigroup (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) • formSemigroup μ t.toNNReal f) (Ioi 0) := by
  have hb := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖f‖
  refine hb.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((continuous_formSemigroup_apply μ f).comp continuous_real_toNNReal)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_formSemigroup_apply_le μ t.toNNReal f) (Real.exp_nonneg _)

private theorem normalizedResolventGradient_norm_sq_le_of_semigroup_bound (μ : Law)
    (f : ConfigurationL2 μ) {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t →
      ⟪f, f - formSemigroup μ t.toNNReal f⟫ ≤ C * t)
    (n : ℕ) : ‖normalizedResolventGradient μ n f‖ ^ 2 ≤ C := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  let g := normalizedResolventSequence μ n f
  have hg : g = a • formResolvent μ ha f := rfl
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hT := integrableOn_discounted_formSemigroup μ ha f
  have hInt : IntegrableOn (fun t : ℝ => Real.exp (-a * t) • (f - formSemigroup μ t.toNNReal f)) (Ioi 0) := by
    refine ((hExp.smul_const f).sub hT).congr (Eventually.of_forall fun t => ?_)
    change Real.exp (-a * t) • f - Real.exp (-a * t) • formSemigroup μ t.toNNReal f =
      Real.exp (-a * t) • (f - formSemigroup μ t.toNNReal f)
    exact (smul_sub _ _ _).symm
  have hVec :
      (∫ t : ℝ in Ioi 0, Real.exp (-a * t) • (f - formSemigroup μ t.toNNReal f)) =
        a⁻¹ • f - formResolvent μ ha f := by
    simp_rw [smul_sub]
    have hTValue := integral_discounted_formSemigroup_eq_formResolvent μ ha f
    rw [integral_Ici_eq_integral_Ioi] at hTValue
    rw [integral_sub (hExp.smul_const f) hT, integral_smul_const, hTValue,
      integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp
  have hInner :
      (∫ t : ℝ in Ioi 0, Real.exp (-a * t) * ⟪f, f - formSemigroup μ t.toNNReal f⟫) =
        ⟪f, a⁻¹ • f - formResolvent μ ha f⟫ := by
    rw [← hVec, ← integral_inner hInt f]
    simp only [real_inner_smul_right]
  have hDom : (∫ t : ℝ in Ioi 0, Real.exp (-a * t) * ⟪f, f - formSemigroup μ t.toNNReal f⟫) ≤
      C * (a⁻¹ ^ 2) := by
    have hInt' := hInt.const_inner (𝕜 := ℝ) f
    simp only [real_inner_smul_right] at hInt'
    rw [← integral_time_mul_exp_neg ha, ← integral_const_mul]
    apply integral_mono_ae hInt' ((integrableOn_time_mul_exp_neg ha).const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_nonneg (-a * t))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  rw [hInner] at hDom
  have hV := normalizedResolventGradient_variational μ n f (normalizedResolventGradient_mem μ n f)
  change a * ⟪g, g⟫ + ⟪normalizedResolventGradient μ n f, normalizedResolventGradient μ n f⟫ =
    a * ⟪f, g⟫ at hV
  rw [energyHilbert_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hV
  have hEnergy : ‖normalizedResolventGradient μ n f‖ ^ 2 ≤ a * ⟪f, f - g⟫ := by
    have hNN : 0 ≤ a * ⟪f - g, f - g⟫ := mul_nonneg ha.le real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, real_inner_comm f g, real_inner_self_eq_norm_sq] at hNN
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith only [hNN, hV]
  have hScale : a * ⟪f, f - g⟫ = a ^ 2 * ⟪f, a⁻¹ • f - formResolvent μ ha f⟫ := by
    rw [hg, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    field_simp
  rw [hScale] at hEnergy
  have hB := mul_le_mul_of_nonneg_left hDom (sq_nonneg a)
  have hCancel : a ^ 2 * (C * a⁻¹ ^ 2) = C := by field_simp
  exact hEnergy.trans (hB.trans_eq hCancel)

/-- A finite small-time quadratic limit forces membership in the same
closed graph on which the variational resolvent was constructed. -/
theorem exists_closedEnergyHilbertGraph_of_semigroupQuadraticLimit (μ : Law)
    (f : ConfigurationL2 μ) (e : ℝ)
    (h : Tendsto (fun t : ℝ => ⟪f, f - formSemigroup μ t.toNNReal f⟫ / t) (𝓝[>] 0) (𝓝 e)) :
    ∃ d, (f, d) ∈ closedEnergyHilbertGraph μ := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < t →
      ⟪f, f - formSemigroup μ t.toNNReal f⟫ / t < e + 1 :=
    eventually_nhdsWithin_iff.mp (h.eventually (eventually_lt_nhds (by linarith : e < e + 1)))
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff.mp hNear
  let C := max 0 (max (e + 1) (2 * ‖f‖ ^ 2 / δ))
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC (t : ℝ) (ht : 0 < t) : ⟪f, f - formSemigroup μ t.toNNReal f⟫ ≤ C * t := by
    rcases lt_or_ge t δ with htd | htd
    · have hh := hSmall (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htd) ht
      exact (div_lt_iff₀ ht).mp hh |>.le.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 0 _)) ht.le)
    · have hb : ⟪f, f - formSemigroup μ t.toNNReal f⟫ ≤ 2 * ‖f‖ ^ 2 := by
        calc
          _ ≤ ‖f‖ * ‖f - formSemigroup μ t.toNNReal f‖ := real_inner_le_norm _ _
          _ ≤ ‖f‖ * (‖f‖ + ‖f‖) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add_right (norm_formSemigroup_apply_le μ t.toNNReal f) _))
            (norm_nonneg _)
          _ = _ := by ring
      have hv : 2 * ‖f‖ ^ 2 / δ ≤ C := (le_max_right _ _).trans (le_max_right 0 _)
      exact hb.trans (((div_le_iff₀ hδ).mp hv).trans (mul_le_mul_of_nonneg_left htd hC0))
  let B := {u : ConfigurationL2 μ | ∃ d : EnergyHilbert μ,
    (u, d) ∈ closedEnergyHilbertGraph μ ∧ ‖d‖ ≤ Real.sqrt C}
  have hClosed : IsClosed B := isClosed_exists_graph_norm_le (closedEnergyHilbertGraph μ)
    (isClosed_closedEnergyHilbertGraph μ) _
  have hf : f ∈ B := by
    apply hClosed.mem_of_tendsto (normalizedResolventSequence_tendsto_apply μ f)
    exact Eventually.of_forall fun n => ⟨normalizedResolventGradient μ n f,
      normalizedResolventGradient_mem μ n f,
      (Real.le_sqrt (norm_nonneg _) hC0).mpr (normalizedResolventGradient_norm_sq_le_of_semigroup_bound μ f hC n)⟩
  obtain ⟨d, hd, _⟩ := hf
  exact ⟨d, hd⟩

/-- The exact small-time quadratic-form characterization on the
nonnegative real time line. -/
theorem semigroupQuadraticLimit_iff_closedEnergyHilbertGraph {μ : Law} (hcl : Closable μ)
    (f : ConfigurationL2 μ) (e : ℝ) :
    Tendsto (fun t : ℝ≥0 => ⟪f - formSemigroup μ t f, f⟫ / (t : ℝ)) (𝓝[>] 0) (𝓝 e) ↔
      ∃ d, (f, d) ∈ closedEnergyHilbertGraph μ ∧ ‖d‖ ^ 2 = e := by
  have hCast : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
    change (𝓝[>] (0 : ℝ≥0)).map ((↑) : ℝ≥0 → ℝ) ≤ _
    rw [NNReal.map_coe_nhdsGT, NNReal.coe_zero]
  have hForward (d : EnergyHilbert μ) (hd : (f, d) ∈ closedEnergyHilbertGraph μ) :
      Tendsto (fun t : ℝ≥0 => ⟪f - formSemigroup μ t f, f⟫ / (t : ℝ))
        (𝓝[>] 0) (𝓝 (‖d‖ ^ 2)) := by
    have h := (formSemigroup_weak_quotient_tendsto hcl hd hd).comp hCast
    have hdSq := energyHilbert_inner_self_eq_norm_sq d
    simpa only [Function.comp_def, Real.toNNReal_coe, hdSq,
      real_inner_comm f (f - formSemigroup μ _ f)] using h
  constructor
  · intro h
    have hMap : Tendsto (fun t : ℝ => ⟪f, f - formSemigroup μ t.toNNReal f⟫ / t) (𝓝[>] 0) (𝓝 e) := by
      rw [← NNReal.coe_zero, ← NNReal.map_coe_nhdsGT]
      apply tendsto_map'_iff.mpr
      simpa only [Function.comp_def, Real.toNNReal_coe, real_inner_comm f (f - formSemigroup μ _ f)] using h
    obtain ⟨d, hd⟩ := exists_closedEnergyHilbertGraph_of_semigroupQuadraticLimit μ f e hMap
    exact ⟨d, hd, tendsto_nhds_unique (hForward d hd) h⟩
  · rintro ⟨d, hd, rfl⟩
    exact hForward d hd

end

end CollisionNoncollision

end
