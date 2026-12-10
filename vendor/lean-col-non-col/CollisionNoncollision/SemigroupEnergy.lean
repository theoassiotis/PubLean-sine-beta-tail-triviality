module

public import CollisionNoncollision.FormSemigroup
public import CollisionNoncollision.ClosedEnergyLowerSemicontinuity
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Positive-time smoothing into the exact form domain. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

private theorem yosidaGenerator_isSymmetric (μ : Law) (n : ℕ) : (yosidaGenerator μ n).IsSymmetric := by
  intro f g
  let P := normalizedResolventSequence μ n
  let a := (n : ℝ) + 1
  change ⟪a • (P f - f), g⟫ = ⟪f, a • (P g - g)⟫
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  exact congrArg (fun x => a * (x - ⟪f, g⟫)) (normalizedResolventSequence_isSymmetric μ n f g)

private theorem yosidaGenerator_inner_nonpos (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) :
    ⟪yosidaGenerator μ n f, f⟫ ≤ 0 := by
  let P := normalizedResolventSequence μ n
  let a := (n : ℝ) + 1
  change ⟪a • (P f - f), f⟫ ≤ 0
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (by dsimp [a]; positivity)
  apply sub_nonpos.mpr
  calc
    ⟪P f, f⟫ ≤ ‖P f‖ * ‖f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_normalizedResolventSequence_apply_le μ n f) (norm_nonneg f)
    _ = ‖f‖ ^ 2 := (pow_two _).symm

private theorem hasDerivAt_yosidaSemigroup_apply_left (μ : Law) (n : ℕ) (t : ℝ)
    (f : ConfigurationL2 μ) :
    HasDerivAt (fun s => yosidaSemigroup μ n s f) (yosidaGenerator μ n (yosidaSemigroup μ n t f)) t := by
  have hc := congrArg (fun T : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ => T f)
    (yosidaGenerator_commute_yosidaSemigroup μ n n t).eq
  change yosidaGenerator μ n (yosidaSemigroup μ n t f) =
    yosidaSemigroup μ n t (yosidaGenerator μ n f) at hc
  rw [hc]
  exact hasDerivAt_yosidaSemigroup_apply μ n t f

private theorem yosidaSemigroup_energy_bound (μ : Law) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (f : ConfigurationL2 μ) :
    -⟪yosidaGenerator μ n (yosidaSemigroup μ n t f), yosidaSemigroup μ n t f⟫ ≤
      ‖f‖ ^ 2 / (2 * t) := by
  let A := yosidaGenerator μ n
  let v (s : ℝ) := yosidaSemigroup μ n s f
  let E (s : ℝ) := -⟪A (v s), v s⟫
  have hV (s : ℝ) : HasDerivAt v (A (v s)) s := hasDerivAt_yosidaSemigroup_apply_left μ n s f
  have hE (s : ℝ) : HasDerivAt E (-2 * ‖A (v s)‖ ^ 2) s := by
    have hf := (hasDerivAt_const s A).clm_apply (hV s)
    have hf' : HasDerivAt (fun u => A (v u)) (A (A (v s))) s := by simpa using hf
    have h := (HasDerivAt.inner ℝ hf' (hV s)).neg
    convert h using 1
    rw [show ⟪A (A (v s)), v s⟫ = ⟪A (v s), A (v s)⟫ from
      yosidaGenerator_isSymmetric μ n _ _, real_inner_self_eq_norm_sq]
    ring
  have hAnti : Antitone E := antitone_of_deriv_nonpos
    (fun s => (hE s).differentiableAt) (fun s => by
      rw [(hE s).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  let F (s : ℝ) := ⟪v s, v s⟫ + (2 * E t) * s
  have hF (s : ℝ) : HasDerivAt F (-2 * E s + 2 * E t) s := by
    have h := (HasDerivAt.inner ℝ (hV s) (hV s)).add ((hasDerivAt_id s).const_mul (2 * E t))
    convert h using 1
    · rfl
    rw [real_inner_comm (A (v s)) (v s), mul_one]
    dsimp only [E]
    ring
  have hFanti : AntitoneOn F (Icc (0 : ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt)
    intro s hs
    have hEt := hAnti (interior_subset hs).2
    rw [(hF s).deriv]
    linarith
  have hFt := hFanti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  change ⟪v t, v t⟫ + (2 * E t) * t ≤ ⟪v 0, v 0⟫ + (2 * E t) * 0 at hFt
  have hv0 : v 0 = f := by simp [v, yosidaSemigroup_zero]
  simp only [hv0, real_inner_self_eq_norm_sq, mul_zero, add_zero] at hFt
  refine (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr ?_
  change E t * (2 * t) ≤ ‖f‖ ^ 2
  nlinarith only [hFt, sq_nonneg ‖v t‖]

private theorem normalizedResolvent_energy_le (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) :
    ∃ w : EnergyHilbert μ, (normalizedResolventSequence μ n f, w) ∈ closedEnergyHilbertGraph μ ∧
      ‖w‖ ^ 2 ≤ -⟪yosidaGenerator μ n f, f⟫ := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let u := normalizedResolventSequence μ n f
  obtain ⟨z, hz, he⟩ := formResolvent_variational μ ha f
  let w := a • z
  have hw : (u, w) ∈ closedEnergyHilbertGraph μ := (closedEnergyHilbertGraph μ).smul_mem a hz
  have h : a * ⟪u, u⟫ + ‖w‖ ^ 2 = a * ⟪f, u⟫ := by
    have h₁ := he u w hw
    have h₂ : a * ⟪u, u⟫ + ⟪w, w⟫ = a * ⟪f, u⟫ := by
      change a * ⟪a • formResolvent μ ha f, u⟫ + ⟪a • z, w⟫ = _
      rw [real_inner_smul_left, real_inner_smul_left (F := EnergyHilbert μ)]
      linear_combination a * h₁
    simpa only [real_inner_self_eq_norm_sq (F := EnergyHilbert μ)] using h₂
  refine ⟨w, hw, ?_⟩
  change ‖w‖ ^ 2 ≤ -⟪a • (u - f), f⟫
  rw [real_inner_smul_left, inner_sub_left]
  have hns := real_inner_self_nonneg (x := u - f)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u f] at hns
  rw [real_inner_comm u f] at h
  nlinarith only [h, mul_nonneg ha.le hns]

/-- The smoothing bound holds in the actual closed energy graph. -/
theorem formSemigroup_graph_energy_le (μ : Law) {t : ℝ≥0} (ht : 0 < t)
    (f : ConfigurationL2 μ) :
    ∃ w : EnergyHilbert μ, (formSemigroup μ t f, w) ∈ closedEnergyHilbertGraph μ ∧
      ‖w‖ ^ 2 ≤ ‖f‖ ^ 2 / (2 * (t : ℝ)) := by
  let u (n : ℕ) := normalizedResolventSequence μ n (yosidaSemigroup μ n t f)
  let T := formSemigroup μ t f
  have htR : 0 < (t : ℝ) := ht
  have hΔ : Tendsto (fun n => normalizedResolventSequence μ n (yosidaSemigroup μ n t f - T))
      atTop (𝓝 (0 : ConfigurationL2 μ)) := by
    apply squeeze_zero_norm (fun n => norm_normalizedResolventSequence_apply_le μ n _)
    have hv : Tendsto (fun n => yosidaSemigroup μ n t f) atTop (𝓝 T) :=
      tendsto_yosidaSemigroup_apply μ t f
    simpa only [sub_self, norm_zero] using
      (hv.sub (tendsto_const_nhds (x := T))).norm
  have hlim : Tendsto u atTop (𝓝 T) := by
    simpa only [map_sub, sub_add_cancel, zero_add, u] using
      hΔ.add (normalizedResolventSequence_tendsto_apply μ T)
  let C := ‖f‖ ^ 2 / (2 * (t : ℝ))
  let B := Real.sqrt C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : B ^ 2 = C := Real.sq_sqrt hC
  have hClosed := isClosed_exists_graph_norm_le (closedEnergyHilbertGraph μ)
    (isClosed_closedEnergyHilbertGraph μ) B
  have hIn (n : ℕ) : u n ∈
      {k | ∃ w : EnergyHilbert μ, (k, w) ∈ closedEnergyHilbertGraph μ ∧ ‖w‖ ≤ B} := by
    obtain ⟨w, hw, hb⟩ := normalizedResolvent_energy_le μ n (yosidaSemigroup μ n t f)
    have hle : ‖w‖ ^ 2 ≤ B ^ 2 := by
      rw [hB]
      exact hb.trans (yosidaSemigroup_energy_bound μ n htR f)
    exact ⟨w, hw, le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hle⟩
  obtain ⟨w, hw, hb⟩ := hClosed.mem_of_tendsto hlim (Eventually.of_forall hIn)
  refine ⟨w, hw, ?_⟩
  change ‖w‖ ^ 2 ≤ C
  rw [← hB]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem closedDomain_formSemigroup (μ : Law) {t : ℝ≥0} (ht : 0 < t) (f : ConfigurationL2 μ) :
    ClosedDomain μ (formSemigroup μ t f : Configuration → ℝ) := by
  let u := formSemigroup μ t f
  obtain ⟨w, hw, _⟩ := formSemigroup_graph_energy_le μ ht f
  refine ⟨ENNReal.ofReal (‖w‖ ^ 2), (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp u)).mpr
    ⟨w, ?_, rfl⟩⟩
  rwa [Lp.toLp_coeFn]

/-- An actual representative of a positive-time value has the same
closed-domain membership and the quantitative form-norm bound. -/
theorem closedDomain_and_formNormSq_le_of_formSemigroup_ae_eq {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) (f : ConfigurationL2 μ) {g : Configuration → ℝ}
    (hg : g =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t f : Configuration → ℝ)) :
    ClosedDomain μ g ∧ formNormSq μ g ≤ ENNReal.ofReal ((1 + (2 * (t : ℝ))⁻¹) * ‖f‖ ^ 2) := by
  let u := formSemigroup μ t f
  have hgLp : MemLp g 2 (μ : Measure Configuration) := (Lp.memLp u).ae_eq hg.symm
  have hgClass : hgLp.toLp g = u := Lp.ext (hgLp.coeFn_toLp.trans hg)
  obtain ⟨w, hw, hE⟩ := formSemigroup_graph_energy_le μ ht f
  have hGraph : (hgLp.toLp g, w) ∈ closedEnergyHilbertGraph μ := by rwa [hgClass]
  refine ⟨⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hgLp).mpr ⟨w, hGraph, rfl⟩⟩, ?_⟩
  rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl hgLp hGraph,
    l2DistanceSq_zero_eq_ofReal_norm hgLp, hgClass, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_formSemigroup_apply_le μ t f) _
  have he : ‖f‖ ^ 2 / (2 * (t : ℝ)) + ‖f‖ ^ 2 = (1 + (2 * (t : ℝ))⁻¹) * ‖f‖ ^ 2 := by
    rw [div_eq_mul_inv]; ring
  exact (add_le_add hE hn).trans_eq he

theorem tendsto_formNormSq_sub_of_formSemigroup_versions {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {f : ℕ → ConfigurationL2 μ} {f' : ConfigurationL2 μ}
    (hf : Tendsto f atTop (𝓝 f')) {g : ℕ → Configuration → ℝ} {g' : Configuration → ℝ}
    (hg : ∀ n, g n =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t (f n) : Configuration → ℝ))
    (hg' : g' =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t f' : Configuration → ℝ)) :
    Tendsto (fun n => formNormSq μ (g n - g')) atTop (𝓝 0) := by
  have he (n : ℕ) : (g n - g') =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ t (f n - f') : Configuration → ℝ) := by
    rw [map_sub]
    exact ((hg n).sub hg').trans (Lp.coeFn_sub _ _).symm
  have hnorm : Tendsto (fun n => ‖f n - f'‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hf.sub (tendsto_const_nhds (x := f'))).norm
  have hbound := ENNReal.tendsto_ofReal ((hnorm.pow 2).const_mul (1 + (2 * (t : ℝ))⁻¹))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n =>
      (closedDomain_and_formNormSq_le_of_formSemigroup_ae_eq hcl ht (f n - f') (he n)).2)

end

end CollisionNoncollision

end
