module

public import CollisionNoncollision.ResolventProbes
public import CollisionNoncollision.ProperTransitionAction

/-! Bounded Borel quasi-continuous resolvent probes for the proper configuration kernel. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem closedDomain_formResolvent (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    ClosedDomain μ (formResolvent μ ha f : Configuration → ℝ) := by
  obtain ⟨w, hw, _⟩ := formResolvent_variational μ ha f
  refine ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp _)).mpr ⟨w, ?_, rfl⟩⟩
  rwa [Lp.toLp_coeFn]

/-- A positive bounded resolvent admits a bounded everywhere, Borel,
quasi-continuous representative in the actual form domain. -/
theorem exists_bounded_borel_quasiContinuous_resolventProbe {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1) :
    ∃ e : Configuration → ℝ, Measurable e ∧ QuasiContinuous μ e ∧
      (∀ θ, e θ ∈ Icc (0 : ℝ) a⁻¹) ∧
      e =ᵐ[(μ : Measure Configuration)] (formResolvent μ ha f : Configuration → ℝ) ∧
      ClosedDomain μ e := by
  let u := formResolvent μ ha f
  obtain ⟨g, hgm, hug, hgq⟩ := exists_borel_quasiContinuous_version hcl (closedDomain_formResolvent μ ha f)
  let e : Configuration → ℝ := fun θ => max 0 (min (g θ) a⁻¹)
  have hem : Measurable e := measurable_const.max (hgm.min measurable_const)
  have heq : QuasiContinuous μ e := hgq.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
  have hb (θ : Configuration) : e θ ∈ Icc (0 : ℝ) a⁻¹ :=
    ⟨le_max_left _ _, max_le (inv_nonneg.mpr ha.le) (min_le_right _ _)⟩
  have hRep : e =ᵐ[(μ : Measure Configuration)] (u : Configuration → ℝ) := by
    filter_upwards [hug, ae_formResolvent_mem_Icc hcl ha f hf] with θ hθ hB
    change max 0 (min (g θ) a⁻¹) = u θ
    rw [← hθ, min_eq_left hB.2, max_eq_right hB.1]
  have heLp : MemLp e 2 (μ : Measure Configuration) := (Lp.memLp u).ae_eq hRep.symm
  have hClass : heLp.toLp e = u := Lp.ext (heLp.coeFn_toLp.trans hRep)
  obtain ⟨w, hw, _⟩ := formResolvent_variational μ ha f
  have hd : ClosedDomain μ e := ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph heLp).mpr
    ⟨w, by rwa [hClass], rfl⟩⟩
  exact ⟨e, hem, heq, hb, hRep, hd⟩

/-- Excessivity transfers to every supplied Borel quasi-continuous
representative of the actual variational resolvent, on the original capacity scale. -/
theorem quasiEverywhere_discounted_properKernel_resolventProbe_le {μ : Law} (hcl : Closable μ)
    {a : ℝ} (ha : 0 < a) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) 1)
    {e : Configuration → ℝ} (hem : Measurable e) (heq : QuasiContinuous μ e)
    (hRep : e =ᵐ[(μ : Measure Configuration)] (formResolvent μ ha f : Configuration → ℝ))
    (t : ℝ≥0) :
    QuasiEverywhere μ (fun θ => Real.exp (-a * (t : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl t θ) ≤ e θ) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | ht
  · subst t
    have hAll (θ : Configuration) : Real.exp (-a * ((0 : ℝ≥0) : ℝ)) *
        (∫ η, e η ∂properFormTransitionKernel hcl 0 θ) ≤ e θ := by
      rw [properFormTransitionKernel_zero, Kernel.id_apply, integral_dirac]
      simp
    simp only [QuasiEverywhere, hAll, not_true_eq_false, ofPred_false, capacity_empty_eq_zero]
  · have heLp : MemLp e 2 (μ : Measure Configuration) :=
      (Lp.memLp (formResolvent μ ha f)).ae_eq hRep.symm
    have hClass : heLp.toLp e = formResolvent μ ha f := Lp.ext (heLp.coeFn_toLp.trans hRep)
    have hQC := (quasiContinuous_integral_properFormTransitionKernel hcl ht hem heLp).smul
      (Real.exp (-a * (t : ℝ)))
    apply QuasiContinuous.quasiEverywhere_le_of_ae_le hcl hQC heq
    have hAction := ae_integral_properFormTransitionKernel_eq hcl t hem heLp
    rw [hClass] at hAction
    filter_upwards [hAction, hRep, ae_discounted_formSemigroup_formResolvent_le hcl ha f hf t]
      with θ hT he hb
    change Real.exp (-a * (t : ℝ)) * (∫ η, e η ∂properFormTransitionKernel hcl t θ) ≤ e θ
    rw [hT, he]
    exact hb

/-- One capacity-zero exceptional set suffices for any prescribed countable
collection of probe/time pairs. -/
theorem quasiEverywhere_countable_discounted_properKernel_resolventProbe_le {μ : Law}
    (hcl : Closable μ) {ι : Type*} [Countable ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (f : ι → ConfigurationL2 μ)
    (hf : ∀ i, ∀ᵐ θ ∂(μ : Measure Configuration), f i θ ∈ Icc (0 : ℝ) 1)
    (e : ι → Configuration → ℝ) (hem : ∀ i, Measurable (e i))
    (heq : ∀ i, QuasiContinuous μ (e i))
    (hRep : ∀ i, e i =ᵐ[(μ : Measure Configuration)]
      (formResolvent μ (ha i) (f i) : Configuration → ℝ))
    (t : ι → ℝ≥0) :
    QuasiEverywhere μ (fun θ => ∀ i, Real.exp (-a i * (t i : ℝ)) *
      (∫ η, e i η ∂properFormTransitionKernel hcl (t i) θ) ≤ e i θ) :=
  QuasiEverywhere.forall_countable hcl fun i =>
    quasiEverywhere_discounted_properKernel_resolventProbe_le hcl (ha i) (f i) (hf i)
      (hem i) (heq i) (hRep i) (t i)

end

end CollisionNoncollision

end
