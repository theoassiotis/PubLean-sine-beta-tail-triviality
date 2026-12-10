module

public import CollisionNoncollision.StrongSemigroupGraphContinuity
public import CollisionNoncollision.ProperTransitionAction

/-! Quasi-everywhere subsequence traces at time zero from exact graph continuity. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem tendsto_formNormSq_sub_of_semigroup_time_zero_versions {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hf : ClosedDomain μ f) (t : ℕ → ℝ≥0) (ht : Tendsto t atTop (𝓝 0))
    (g : ℕ → Configuration → ℝ)
    (hg : ∀ n, g n =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ (t n) (hfLp.toLp f) : Configuration → ℝ)) :
    (∀ n, ClosedDomain μ (g n)) ∧
      Tendsto (fun n => formNormSq μ (g n - f)) atTop (𝓝 0) := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mp hf.choose_spec
  let p : closedEnergyHilbertGraph μ := ⟨(hfLp.toLp f, v), hv⟩
  let w (n : ℕ) := (closedGraphSemigroup μ (t n) p).val.2
  have hF : Tendsto (fun n => formSemigroup μ (t n) (hfLp.toLp f)) atTop (𝓝 (hfLp.toLp f)) := by
    have h := ((continuous_formSemigroup_apply μ (hfLp.toLp f)).tendsto 0).comp ht
    simpa only [Function.comp_def, formSemigroup_zero, one_apply_eq_self] using h
  have hG : Tendsto w atTop (𝓝 v) := tendsto_energyHilbert_of_graph_norm_le hcl hv hF
    (fun n => (closedGraphSemigroup μ (t n) p).property)
    (fun n => closedGraphSemigroup_norm_snd_le μ (t n) p)
  have hLp (n : ℕ) : MemLp (g n) 2 (μ : Measure Configuration) :=
    (Lp.memLp (formSemigroup μ (t n) (hfLp.toLp f))).ae_eq (hg n).symm
  have hClass (n : ℕ) : (hLp n).toLp (g n) = formSemigroup μ (t n) (hfLp.toLp f) :=
    Lp.ext ((hLp n).coeFn_toLp.trans (hg n))
  have hGraph (n : ℕ) : ((hLp n).toLp (g n), w n) ∈ closedEnergyHilbertGraph μ := by
    rw [hClass]
    exact (closedGraphSemigroup μ (t n) p).property
  have hd (n : ℕ) : ClosedDomain μ (g n) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (hLp n)).mpr ⟨w n, hGraph n, rfl⟩⟩
  refine ⟨hd, ?_⟩
  have hFormula (n : ℕ) : formNormSq μ (g n - f) =
      ENNReal.ofReal (‖w n - v‖ ^ 2) +
        ENNReal.ofReal (‖formSemigroup μ (t n) (hfLp.toLp f) - hfLp.toLp f‖ ^ 2) := by
    have hPair : (((hLp n).sub hfLp).toLp (g n - f), w n - v) ∈ closedEnergyHilbertGraph μ := by
      rw [(hLp n).toLp_sub hfLp]
      exact (closedEnergyHilbertGraph μ).sub_mem (hGraph n) hv
    rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl ((hLp n).sub hfLp) hPair,
      l2DistanceSq_zero_eq_ofReal_norm ((hLp n).sub hfLp), (hLp n).toLp_sub hfLp, hClass]
  have hGrad := ENNReal.tendsto_ofReal
    (((hG.sub (tendsto_const_nhds (x := v))).norm).pow 2)
  have hMass := ENNReal.tendsto_ofReal
    (((hF.sub (tendsto_const_nhds (x := hfLp.toLp f))).norm).pow 2)
  simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] at hGrad hMass
  have hSum := hGrad.add hMass
  simp only [add_zero] at hSum
  simpa only [hFormula] using hSum

theorem exists_strictMono_qe_semigroup_time_zero_version_tendsto {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hf : ClosedDomain μ f) (hfq : QuasiContinuous μ f)
    (t : ℕ → ℝ≥0) (ht : Tendsto t atTop (𝓝 0)) (g : ℕ → Configuration → ℝ)
    (hg : ∀ n, g n =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ (t n) (hfLp.toLp f) : Configuration → ℝ))
    (hgq : ∀ n, QuasiContinuous μ (g n)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ
      (fun θ => Tendsto (fun n => g (ns n) θ) atTop (𝓝 (f θ))) := by
  have h := tendsto_formNormSq_sub_of_semigroup_time_zero_versions hcl hfLp hf t ht g hg
  exact exists_strictMono_quasiEverywhere_tendsto_of_formNormSq_tendsto_zero hcl g f
    h.1 hf hgq hfq h.2

/-- Actual proper-kernel transitions of every continuous closed-domain test
have a subsequence agreeing quasi everywhere with the original time-zero trace.
No pointwise spatial bound or exceptional-set hypothesis is required. -/
theorem exists_strictMono_qe_properKernel_time_zero_tendsto {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : Continuous f) (hfd : ClosedDomain μ f)
    (t : ℕ → ℝ≥0) (htpos : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => ∫ η, f η ∂properFormTransitionKernel hcl (t (ns n)) θ)
        atTop (𝓝 (f θ))) := by
  exact exists_strictMono_qe_semigroup_time_zero_version_tendsto hcl hfd.choose_spec.1 hfd
    (quasiContinuous_of_continuous hf) t ht
    (fun n θ => ∫ η, f η ∂properFormTransitionKernel hcl (t n) θ)
    (fun n => ae_integral_properFormTransitionKernel_eq hcl (t n) hf.measurable hfd.choose_spec.1)
    (fun n => quasiContinuous_integral_properFormTransitionKernel hcl (htpos n)
      hf.measurable hfd.choose_spec.1)

/-- Two continuous form-domain observables, for example `g` and `g²`,
can use one and the same time-zero subsequence and exceptional set. -/
theorem exists_strictMono_qe_properKernel_time_zero_tendsto_pair {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : Continuous f) (hfd : ClosedDomain μ f)
    (hg : Continuous g) (hgd : ClosedDomain μ g)
    (t : ℕ → ℝ≥0) (htpos : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => ∫ η, f η ∂properFormTransitionKernel hcl (t (ns n)) θ)
        atTop (𝓝 (f θ)) ∧
      Tendsto (fun n => ∫ η, g η ∂properFormTransitionKernel hcl (t (ns n)) θ)
        atTop (𝓝 (g θ))) := by
  obtain ⟨ns, hns, hfLim⟩ := exists_strictMono_qe_properKernel_time_zero_tendsto hcl hf hfd t htpos ht
  obtain ⟨ms, hms, hgLim⟩ := exists_strictMono_qe_properKernel_time_zero_tendsto hcl hg hgd
    (t ∘ ns) (fun n => htpos (ns n)) (ht.comp hns.tendsto_atTop)
  refine ⟨ns ∘ ms, hns.comp hms, (QuasiEverywhere.and hcl hfLim hgLim).mono ?_⟩
  intro θ hθ
  exact ⟨hθ.1.comp hms.tendsto_atTop, hθ.2⟩

end

end CollisionNoncollision

end
