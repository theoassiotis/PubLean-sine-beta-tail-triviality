module

public import CollisionNoncollision.YosidaApproximant
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The bounded Yosida semigroups are conservative Markov contractions. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

def poissonWeight (c : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-c) * (((k.factorial : ℝ)⁻¹) * c ^ k)

theorem poissonWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ poissonWeight c k := by
  unfold poissonWeight
  positivity

theorem hasSum_poissonWeight (c : ℝ) : HasSum (poissonWeight c) 1 := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c
  rw [← Real.exp_eq_exp_ℝ] at hs
  have h := hs.mul_left (Real.exp (-c))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  simp only [smul_eq_mul] at h
  exact h

theorem hasSum_yosidaSemigroup_apply (μ : Law) (n : ℕ) (t : ℝ) (f : ConfigurationL2 μ) :
    HasSum (fun k : ℕ =>
      poissonWeight (t * ((n : ℝ) + 1)) k • ((normalizedResolventSequence μ n) ^ k) f)
      (yosidaSemigroup μ n t f) := by
  let c := t * ((n : ℝ) + 1)
  let R := normalizedResolventSequence μ n
  have hscaled (k : ℕ) : ((c • R) ^ k) f = c ^ k • (R ^ k) f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (c • R) k, pow_succ' c k, pow_succ' R k]
      change c • R (((c • R) ^ k) f) = (c * c ^ k) • R ((R ^ k) f)
      rw [ih, map_smul, smul_smul]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • R)
  have h := (hs.mapL (ContinuousLinearMap.apply ℝ (ConfigurationL2 μ) f)).const_smul (Real.exp (-c))
  rw [yosidaSemigroup_eq_scaled_exp]
  simpa only [poissonWeight, ContinuousLinearMap.apply_apply, smul_apply,
    hscaled, smul_smul, mul_assoc] using h

private theorem norm_normalizedResolventSequence_pow_apply_le (μ : Law) (n k : ℕ)
    (f : ConfigurationL2 μ) : ‖((normalizedResolventSequence μ n) ^ k) f‖ ≤ ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (norm_normalizedResolventSequence_apply_le μ n _).trans ih

/-- The approximating semigroups are contractions on the exact reference L². -/
theorem norm_yosidaSemigroup_apply_le (μ : Law) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : ConfigurationL2 μ) : ‖yosidaSemigroup μ n t f‖ ≤ ‖f‖ := by
  let c := t * ((n : ℝ) + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let g (k : ℕ) := poissonWeight c k • ((normalizedResolventSequence μ n) ^ k) f
  have hsg : HasSum g (yosidaSemigroup μ n t f) := hasSum_yosidaSemigroup_apply μ n t f
  have hsum := (hasSum_poissonWeight c).mul_right ‖f‖
  rw [one_mul] at hsum
  have hle (k : ℕ) : ‖g k‖ ≤ poissonWeight c k * ‖f‖ := by
    rw [show g k = poissonWeight c k • ((normalizedResolventSequence μ n) ^ k) f from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (poissonWeight_nonneg hc k)]
    exact mul_le_mul_of_nonneg_left (norm_normalizedResolventSequence_pow_apply_le μ n k f)
      (poissonWeight_nonneg hc k)
  apply le_of_tendsto_of_tendsto' hsg.tendsto_sum_nat.norm hsum.tendsto_sum_nat
  intro k
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hle j)

theorem ae_mem_unitInterval_of_L2_limit {μ : Law} {u : ℕ → ConfigurationL2 μ}
    {v : ConfigurationL2 μ} (h : Tendsto u atTop (𝓝 v))
    (h01 : ∀ n, ∀ᵐ θ ∂(μ : Measure Configuration), u n θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), v θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr h01, hns] with θ hθ hlim
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => hθ (ns n))

private theorem ae_normalizedResolventSequence_pow_mem_Icc {μ : Law} (hcl : Closable μ)
    (n k : ℕ) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ((normalizedResolventSequence μ n) ^ k) f θ ∈ Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ']
    exact ae_normalized_formResolvent_mem_Icc hcl (by positivity : 0 < (n : ℝ) + 1) _ ih

/-- The approximating semigroups preserve the unit interval almost everywhere. -/
theorem ae_yosidaSemigroup_mem_Icc {μ : Law} (hcl : Closable μ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration), yosidaSemigroup μ n t f θ ∈ Icc (0 : ℝ) 1 := by
  let c := t * ((n : ℝ) + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let F (k : ℕ) := ((normalizedResolventSequence μ n) ^ k) f
  let g (k : ℕ) := poissonWeight c k • F k
  have hsg : HasSum g (yosidaSemigroup μ n t f) := hasSum_yosidaSemigroup_apply μ n t f
  apply ae_mem_unitInterval_of_L2_limit hsg.tendsto_sum_nat
  intro k
  have hs := Lp.coeFn_fun_finsetSum (Finset.range k) g
  have hscalar := ae_all_iff.mpr (fun j : ℕ => Lp.coeFn_smul (poissonWeight c j) (F j))
  have hb := ae_all_iff.mpr (fun j => ae_normalizedResolventSequence_pow_mem_Icc hcl n j f hf)
  filter_upwards [hs, hscalar, hb] with θ hs hscalar hb
  rw [hs]
  have he (j : ℕ) : g j θ = poissonWeight c j * F j θ := hscalar j
  simp only [he]
  exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (poissonWeight_nonneg hc j) (hb j).1),
    (Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (poissonWeight_nonneg hc j) (hb j).2)).trans
      (sum_le_hasSum (Finset.range k) (fun j _ => poissonWeight_nonneg hc j) (hasSum_poissonWeight c))⟩

theorem yosidaSemigroup_constant (μ : Law) (n : ℕ) (t c : ℝ) :
    yosidaSemigroup μ n t (constantL2 μ c) = constantL2 μ c := by
  have he (k : ℕ) : (normalizedResolventSequence μ n ^ k) (constantL2 μ c) = constantL2 μ c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change normalizedResolventSequence μ n ((normalizedResolventSequence μ n ^ k) (constantL2 μ c)) = _
      rw [ih]
      exact normalized_formResolvent_constant μ (by positivity : 0 < (n : ℝ) + 1) c
  have h := hasSum_yosidaSemigroup_apply μ n t (constantL2 μ c)
  simp_rw [he] at h
  have h₁ := (hasSum_poissonWeight (t * ((n : ℝ) + 1))).smul_const (constantL2 μ c)
  rw [one_smul] at h₁
  exact h.unique h₁

theorem normalizedResolventSequence_isSymmetric (μ : Law) (n : ℕ) :
    (normalizedResolventSequence μ n).IsSymmetric := by
  intro f g
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let R := formResolvent μ ha
  change ⟪a • R f, g⟫ = ⟪f, a • R g⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  exact congrArg (a * ·) (formResolvent_isSymmetric μ ha f g)

theorem yosidaSemigroup_isSymmetric (μ : Law) (n : ℕ) (t : ℝ) :
    (yosidaSemigroup μ n t).IsSymmetric := by
  intro f g
  let R := normalizedResolventSequence μ n
  let c := t * ((n : ℝ) + 1)
  have symPow (j : ℕ) (x y : ConfigurationL2 μ) : ⟪(R ^ j) x, y⟫ = ⟪x, (R ^ j) y⟫ := by
    induction j generalizing x y with
    | zero => simp
    | succ j ih =>
      calc
        _ = ⟪R ((R ^ j) x), y⟫ := by rw [pow_succ']; rfl
        _ = ⟪(R ^ j) x, R y⟫ := normalizedResolventSequence_isSymmetric μ n _ _
        _ = ⟪x, (R ^ j) (R y)⟫ := ih _ _
        _ = _ := by rw [pow_succ]; rfl
  have hleft : Continuous (fun x : ConfigurationL2 μ => ⟪x, g⟫) := continuous_id.inner continuous_const
  have hright : Continuous (fun x : ConfigurationL2 μ => ⟪f, x⟫) := continuous_const.inner continuous_id
  have h₁ := (hleft.tendsto _).comp
    (hasSum_yosidaSemigroup_apply μ n t f).tendsto_sum_nat
  have h₂ := (hright.tendsto _).comp
    (hasSum_yosidaSemigroup_apply μ n t g).tendsto_sum_nat
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall ?_)
  intro k
  change ⟪∑ j ∈ Finset.range k, poissonWeight c j • (R ^ j) f, g⟫ =
    ⟪f, ∑ j ∈ Finset.range k, poissonWeight c j • (R ^ j) g⟫
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, symPow]

end

end CollisionNoncollision

end
