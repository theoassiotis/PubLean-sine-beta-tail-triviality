module

public import CollisionNoncollision.SemigroupExcessiveOrder
public import CollisionNoncollision.EquilibriumResolvent

/-! Excessivity of actual equilibrium minimizers for the limiting form semigroup.
No diffusion or path kernel is supplied. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section

/-- Exact power bound for the normalized resolvent approximation of a unit equilibrium potential. -/
theorem ae_normalizedResolventSequence_pow_equilibrium_le {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((normalizedResolventSequence μ n) ^ k) (he.choose_spec.1.toLp e) θ ≤
        (((n : ℝ) + 1) / (n : ℝ)) ^ k * (he.choose_spec.1.toLp e) θ := by
  let E := he.choose_spec.1.toLp e
  let P := normalizedResolventSequence μ n
  let q : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < q := div_pos (by positivity) hnR
  have hq1 : 1 ≤ q := (le_div_iff₀ hnR).mpr (by linarith)
  have hE01 : ∀ᵐ θ ∂(μ : Measure Configuration), E θ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [he01, he.choose_spec.1.coeFn_toLp] with θ hθ hrep
    rwa [hrep]
  have hP01 (j : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration), (P ^ j) E θ ∈ Icc (0 : ℝ) 1 := by
    induction j with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hE01
    | succ j ih =>
      rw [pow_succ']
      exact ae_normalized_formResolvent_mem_Icc hcl (by positivity : 0 < (n : ℝ) + 1) _ ih
  have hPe : ∀ᵐ θ ∂(μ : Measure Configuration), P E θ ≤ q * E θ := by
    have hbase := equilibrium_normalized_formResolvent_le hcl he hea hemin he01 hnR
    have hEq : P E = q • ((n : ℝ) • formResolvent μ (add_pos hnR zero_lt_one) E) := by
      change ((n : ℝ) + 1) • formResolvent μ (add_pos hnR zero_lt_one) E = _
      rw [smul_smul]
      congr 1
      dsimp [q]
      field_simp
    rw [hEq]
    filter_upwards [hbase, he.choose_spec.1.coeFn_toLp,
      Lp.coeFn_smul q ((n : ℝ) • formResolvent μ (add_pos hnR zero_lt_one) E)] with θ hb hrep hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul, hrep]
    exact mul_le_mul_of_nonneg_left hb hq.le
  change ∀ᵐ θ ∂(μ : Measure Configuration), (P ^ k) E θ ≤ q ^ k * E θ
  induction k with
  | zero => simp
  | succ k ih =>
    let F := (P ^ k) E
    let G := q ^ k • E
    have hdiff : ∀ᵐ θ ∂(μ : Measure Configuration), G θ - F θ ∈ Icc (0 : ℝ) (q ^ k) := by
      filter_upwards [ih, hP01 k, hE01, Lp.coeFn_smul (q ^ k) E] with θ hb hF hE hG
      change G θ = _ at hG
      rw [hG, Pi.smul_apply, smul_eq_mul]
      refine ⟨sub_nonneg.mpr hb, ?_⟩
      have hg := mul_le_mul_of_nonneg_left hE.2 (pow_nonneg hq.le k)
      simp only [mul_one] at hg
      have hF0 : 0 ≤ F θ := hF.1
      linarith only [hg, hF0]
    have hOrder := ae_normalized_formResolvent_le_of_bounded_sub hcl
      (by positivity : 0 < (n : ℝ) + 1) (pow_pos hq k) F G hdiff
    change ∀ᵐ θ ∂(μ : Measure Configuration), P F θ ≤ P G θ at hOrder
    have hPG : P G = q ^ k • P E := map_smul P (q ^ k) E
    rw [hPG] at hOrder
    rw [pow_succ']
    filter_upwards [hOrder, hPe, Lp.coeFn_smul (q ^ k) (P E)] with θ hOrd hP hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul] at hOrd
    change P F θ ≤ _
    calc
      _ ≤ q ^ k * P E θ := hOrd
      _ ≤ q ^ k * (q * E θ) := mul_le_mul_of_nonneg_left hP (pow_nonneg hq.le k)
      _ = q ^ (k + 1) * E θ := by rw [pow_succ]; ring

/-- Weighted Poisson sum used by the resolvent power bound. -/
theorem hasSum_poissonWeight_mul_pow (c q : ℝ) :
    HasSum (fun k : ℕ => poissonWeight c k * q ^ k) (Real.exp (c * (q - 1))) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c * q)
  rw [← Real.exp_eq_exp_ℝ] at hs
  have h := hs.mul_left (Real.exp (-c))
  have hExp : Real.exp (-c) * Real.exp (c * q) = Real.exp (c * (q - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hExp] at h
  convert h using 1
  funext k
  simp only [poissonWeight, mul_pow]
  ring

/-- Exponential upper bound for each bounded Yosida semigroup, with the exact
error factor `(n+1)/n`. -/
theorem ae_yosidaSemigroup_equilibrium_le {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      yosidaSemigroup μ n t (he.choose_spec.1.toLp e) θ ≤
        Real.exp (t * (((n : ℝ) + 1) / (n : ℝ))) * (he.choose_spec.1.toLp e) θ := by
  let E := he.choose_spec.1.toLp e
  let P := normalizedResolventSequence μ n
  let q : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let c := t * ((n : ℝ) + 1)
  let F (k : ℕ) := (P ^ k) E
  let g (k : ℕ) := poissonWeight c k • F k
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 ≤ q := div_nonneg (by positivity) hnR.le
  have hc : 0 ≤ c := mul_nonneg ht (by positivity)
  have hsg : HasSum g (yosidaSemigroup μ n t E) := hasSum_yosidaSemigroup_apply μ n t E
  have hsum := hasSum_poissonWeight_mul_pow c q
  have hExp : c * (q - 1) = t * q := by
    dsimp [c, q]
    field_simp
    ring
  rw [hExp] at hsum
  apply ae_le_of_L2_tendsto hsg.tendsto_sum_nat
  intro k
  have hs := Lp.coeFn_fun_finsetSum (Finset.range k) g
  have hscalar := ae_all_iff.mpr (fun j : ℕ => Lp.coeFn_smul (poissonWeight c j) (F j))
  have hpow := ae_all_iff.mpr (fun j => ae_normalizedResolventSequence_pow_equilibrium_le hcl he hea hemin he01 hn j)
  filter_upwards [hs, hscalar, hpow, he01, he.choose_spec.1.coeFn_toLp] with θ hs hscalar hpow heθ hrep
  rw [hs]
  have hterm (j : ℕ) : g j θ = poissonWeight c j * F j θ := hscalar j
  simp only [hterm]
  have hE0 : 0 ≤ E θ := by rw [hrep]; exact heθ.1
  calc
    _ ≤ ∑ j ∈ Finset.range k, poissonWeight c j * (q ^ j * E θ) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hpow j) (poissonWeight_nonneg hc j)
    _ = (∑ j ∈ Finset.range k, poissonWeight c j * q ^ j) * E θ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ Real.exp (t * q) * E θ :=
      mul_le_mul_of_nonneg_right
        (sum_le_hasSum (Finset.range k) (fun j _ => mul_nonneg (poissonWeight_nonneg hc j) (pow_nonneg hq j)) hsum) hE0

/-- Discounted bounded approximants are dominated by the actual equilibrium potential. -/
theorem ae_discounted_yosidaSemigroup_equilibrium_le {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Real.exp (-(t * (((n : ℝ) + 1) / (n : ℝ)))) *
        yosidaSemigroup μ n t (he.choose_spec.1.toLp e) θ ≤ (he.choose_spec.1.toLp e) θ := by
  filter_upwards [ae_yosidaSemigroup_equilibrium_le hcl he hea hemin he01 hn ht] with θ hθ
  have hh := mul_le_mul_of_nonneg_left hθ
    (Real.exp_pos (-(t * (((n : ℝ) + 1) / (n : ℝ))))).le
  simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using hh

/-- Every actual unit equilibrium minimizer is `1`-excessive for the limiting
form semigroup. This theorem does not assume any diffusion or path law. -/
theorem ae_discounted_formSemigroup_equilibrium_le {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    (t : Time) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Real.exp (-(t : ℝ)) * formSemigroup μ t (he.choose_spec.1.toLp e) θ ≤ e θ := by
  let E := he.choose_spec.1.toLp e
  let q (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
  let b (n : ℕ) : ℝ := Real.exp (-(t : ℝ) * q n)
  have hqEq (n : ℕ) : q n = 1 + 1 / ((n : ℝ) + 1) := by
    dsimp [q]
    push_cast
    field_simp
  have hq : Tendsto q atTop (𝓝 1) := by
    simp_rw [show q = (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) from funext hqEq]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb : Tendsto b atTop (𝓝 (Real.exp (-(t : ℝ)))) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x := -(t : ℝ))).mul hq).rexp
  have hS := (tendsto_yosidaSemigroup_apply μ t E).comp (tendsto_add_atTop_nat 1)
  have hlim := hb.smul hS
  have hbound (n : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration),
      (b n • yosidaSemigroup μ (n + 1) t E : ConfigurationL2 μ) θ ≤ E θ := by
    have hh := ae_discounted_yosidaSemigroup_equilibrium_le hcl he hea hemin he01
      (Nat.succ_pos n) t.coe_nonneg
    filter_upwards [hh, Lp.coeFn_smul (b n) (yosidaSemigroup μ (n + 1) t E)] with θ hθ hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    simpa only [b, q, neg_mul] using hθ
  have hupper := ae_le_of_L2_tendsto hlim hbound
  filter_upwards [hupper, Lp.coeFn_smul (Real.exp (-(t : ℝ))) (formSemigroup μ t E),
    he.choose_spec.1.coeFn_toLp] with θ hθ hsm hrep
  rw [hsm, Pi.smul_apply, smul_eq_mul, hrep] at hθ
  exact hθ

/-- A single reference-law conull set supports any prescribed countable
collection of equilibrium excessivity inequalities. -/
theorem ae_countable_discounted_formSemigroup_equilibrium_le {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {ι : Type*} [Countable ι] (times : ι → Time) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ i,
      Real.exp (-(times i : ℝ)) * formSemigroup μ (times i) (he.choose_spec.1.toLp e) θ ≤ e θ :=
  ae_all_iff.mpr fun i => ae_discounted_formSemigroup_equilibrium_le hcl he hea hemin he01 (times i)

end
end CollisionNoncollision
