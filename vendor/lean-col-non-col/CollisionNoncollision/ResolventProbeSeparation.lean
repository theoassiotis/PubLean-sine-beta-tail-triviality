module

public import CollisionNoncollision.FormSemigroupGraphConvergence
public import CollisionNoncollision.ResolventProbesVersions
public import CollisionNoncollision.SeparatingCore

/-! The positive, bounded, excessive resolvent probes can be selected to
separate states away from a single capacity-zero set. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section

theorem exists_countable_unit_continuous_core_separating (μ : Law) :
    ∃ f : ℕ → Core μ, (∀ i, Continuous (f i).val) ∧
      (∀ i θ, (f i).val θ ∈ Icc (0 : ℝ) 1) ∧
      ∀ x y : Configuration, x ≠ y → ∃ i, (f i).val x ≠ (f i).val y := by
  obtain ⟨g, hg, hgsep⟩ := exists_countable_continuous_core_separating μ
  choose M hBound using fun i => (g i).property.1.2.1
  let D (i : ℕ) := max (M i) 1
  have hD (i : ℕ) : 0 < D i := zero_lt_one.trans_le (le_max_right _ _)
  let f (i : ℕ) : Core μ := ⟨(1 / (2 * D i)) • ((g i).val + fun _ => D i),
    ((g i).property.add (isCore_const μ (D i))).smul _⟩
  refine ⟨f, fun i => continuous_const.smul ((hg i).add continuous_const), ?_, ?_⟩
  · intro i θ
    change (1 / (2 * D i)) * ((g i).val θ + D i) ∈ Icc (0 : ℝ) 1
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    have hAbs : |(g i).val θ| ≤ D i := (hBound i θ).trans (le_max_left _ _)
    have h := abs_le.mp hAbs
    exact ⟨div_nonneg (by linarith [h.1]) (by positivity),
      (div_le_one₀ (by positivity)).mpr (by linarith [h.2])⟩
  · intro x y hx
    obtain ⟨i, hi⟩ := hgsep x y hx
    refine ⟨i, fun h => hi ?_⟩
    change (1 / (2 * D i)) * ((g i).val x + D i) = (1 / (2 * D i)) * ((g i).val y + D i) at h
    have hcoef : (1 / (2 * D i)) ≠ 0 := by positivity
    exact add_right_cancel (mul_left_cancel₀ hcoef h)

theorem tendsto_formNormSq_sub_of_normalizedResolvent_versions {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hfd : ClosedDomain μ f) (hfLp : MemLp f 2 (μ : Measure Configuration))
    (g : ℕ → Configuration → ℝ)
    (hg : ∀ n, g n =ᵐ[(μ : Measure Configuration)]
      (normalizedResolventSequence μ n (hfLp.toLp f) : Configuration → ℝ)) :
    (∀ n, ClosedDomain μ (g n)) ∧ Tendsto (fun n => formNormSq μ (g n - f)) atTop (𝓝 0) := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mp hfd.choose_spec
  let w (n : ℕ) := normalizedResolventGradient μ n (hfLp.toLp f)
  have hMass := normalizedResolventSequence_tendsto_apply μ (hfLp.toLp f)
  have hGrad := normalizedResolventGradient_tendsto hcl hv
  have hLp (n : ℕ) : MemLp (g n) 2 (μ : Measure Configuration) :=
    (Lp.memLp (normalizedResolventSequence μ n (hfLp.toLp f))).ae_eq (hg n).symm
  have hClass (n : ℕ) : (hLp n).toLp (g n) = normalizedResolventSequence μ n (hfLp.toLp f) :=
    Lp.ext ((hLp n).coeFn_toLp.trans (hg n))
  have hGraph (n : ℕ) : ((hLp n).toLp (g n), w n) ∈ closedEnergyHilbertGraph μ := by
    rw [hClass]
    exact normalizedResolventGradient_mem μ n (hfLp.toLp f)
  refine ⟨fun n => ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (hLp n)).mpr ⟨w n, hGraph n, rfl⟩⟩, ?_⟩
  have hFormula (n : ℕ) : formNormSq μ (g n - f) =
      ENNReal.ofReal (‖w n - v‖ ^ 2) +
        ENNReal.ofReal (‖normalizedResolventSequence μ n (hfLp.toLp f) - hfLp.toLp f‖ ^ 2) := by
    have hPair : (((hLp n).sub hfLp).toLp (g n - f), w n - v) ∈ closedEnergyHilbertGraph μ := by
      rw [(hLp n).toLp_sub hfLp]
      exact (closedEnergyHilbertGraph μ).sub_mem (hGraph n) hv
    rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl ((hLp n).sub hfLp) hPair,
      l2DistanceSq_zero_eq_ofReal_norm ((hLp n).sub hfLp), (hLp n).toLp_sub hfLp, hClass]
  have hG := ENNReal.tendsto_ofReal (((hGrad.sub (tendsto_const_nhds (x := v))).norm).pow 2)
  have hH := ENNReal.tendsto_ofReal (((hMass.sub (tendsto_const_nhds (x := hfLp.toLp f))).norm).pow 2)
  simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] at hG hH
  simpa only [hFormula, add_zero] using hG.add hH

set_option maxHeartbeats 800000 in
theorem exists_countable_bounded_excessive_probes_separating_qe {μ : Law} (hcl : Closable μ) :
    ∃ (e : ℕ → Configuration → ℝ) (a : ℕ → ℝ) (A : Set Configuration),
      capacity μ A = 0 ∧ (∀ n, 0 < a n ∧ Measurable (e n) ∧
        QuasiContinuous μ (e n) ∧ (∀ θ, e n θ ∈ Icc (0 : ℝ) 1)) ∧
      (∀ (n : ℕ) (t : Time), QuasiEverywhere μ (fun θ => Real.exp (-a n * (t : ℝ)) *
        (∫ η, e n η ∂properFormTransitionKernel hcl t θ) ≤ e n θ)) ∧
      ∀ x ∉ A, ∀ y ∉ A, x ≠ y → ∃ n, e n x ≠ e n y := by
  obtain ⟨f, hf, h01, hSep⟩ := exists_countable_unit_continuous_core_separating μ
  let hLp (i : ℕ) := (f i).property.2.1
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hInput (i : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration), ((hLp i).toLp (f i).val) θ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [(hLp i).coeFn_toLp] with θ hθ
    rw [hθ]
    exact h01 i θ
  choose e hem heqc he01 heAE heD using fun i n =>
    exists_bounded_borel_quasiContinuous_resolventProbe hcl (ha n)
      ((hLp i).toLp (f i).val) (hInput i)
  let g (i n : ℕ) := a n • e i n
  have hgAE (i n : ℕ) : g i n =ᵐ[(μ : Measure Configuration)]
      (normalizedResolventSequence μ n ((hLp i).toLp (f i).val) : Configuration → ℝ) := by
    filter_upwards [heAE i n,
      Lp.coeFn_smul (a n) (formResolvent μ (ha n) ((hLp i).toLp (f i).val))] with θ hθ hS
    change a n * e i n θ = _
    rw [hθ]
    exact hS.symm
  have hLimit (i : ℕ) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => g i (ns n) θ) atTop (𝓝 ((f i).val θ))) := by
    have hfd : ClosedDomain μ (f i).val := ⟨_, hasClosedEnergy_of_isCore (f i).property⟩
    have hNorm := tendsto_formNormSq_sub_of_normalizedResolvent_versions hcl hfd (hLp i) (g i) (hgAE i)
    exact exists_strictMono_quasiEverywhere_tendsto_of_formNormSq_tendsto_zero hcl (g i) (f i).val hNorm.1 hfd
      (fun n => (heqc i n).smul (a n)) (quasiContinuous_of_continuous (hf i)) hNorm.2
  choose ns hns hQ using hLimit
  let good (θ : Configuration) : Prop :=
    ∀ i, Tendsto (fun n => g i (ns i n) θ) atTop (𝓝 ((f i).val θ))
  have hGood : QuasiEverywhere μ good := QuasiEverywhere.forall_countable hcl hQ
  let p := Nat.pairEquiv.symm
  refine ⟨fun n => e (p n).1 (p n).2, fun n => a (p n).2, {θ | ¬good θ}, hGood, ?_, ?_, ?_⟩
  · intro n
    refine ⟨ha _, hem _ _, heqc _ _, fun θ => ⟨(he01 _ _ θ).1, (he01 _ _ θ).2.trans ?_⟩⟩
    apply inv_le_one_of_one_le₀
    dsimp [a]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · intro n t
    exact quasiEverywhere_discounted_properKernel_resolventProbe_le hcl (ha _)
      ((hLp (p n).1).toLp (f (p n).1).val) (hInput _) (hem _ _) (heqc _ _) (heAE _ _) t
  · intro x hx y hy hxy
    have hx' : good x := not_not.mp hx
    have hy' : good y := not_not.mp hy
    obtain ⟨i, hi⟩ := hSep x y hxy
    by_contra hn
    push Not at hn
    apply hi
    apply tendsto_nhds_unique (hx' i)
    apply (hy' i).congr
    intro n
    have h := hn (Nat.pairEquiv (i, ns i n))
    have hEq : e i (ns i n) x = e i (ns i n) y := by simpa only [p, Equiv.symm_apply_apply] using h
    exact congrArg (fun z => a (ns i n) * z) hEq.symm

end

end CollisionNoncollision

end
