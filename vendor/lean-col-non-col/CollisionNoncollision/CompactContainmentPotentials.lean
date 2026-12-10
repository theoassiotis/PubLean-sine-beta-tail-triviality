module

public import CollisionNoncollision.EquilibriumSemigroupExcessive
public import CollisionNoncollision.ProperTransitionAction
public import CollisionNoncollision.QuasiContinuousConvergence

/-! Actual compact-nest equilibrium potentials for compact containment. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem IsNest.compl_openCapacity_tendsto_zero {μ : Law} {F : ℕ → Set Configuration}
    (hF : IsNest μ F) : Tendsto (fun n => openCapacity μ (F n)ᶜ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro ε hε
  obtain ⟨g, ⟨k, hg⟩, hgd, hcost⟩ := hF.2.2 (fun _ => 1) (closedDomain_const μ 1) ε hε
  filter_upwards [eventually_ge_atTop k] with n hn
  have hAdm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (F n)ᶜ,
      1 ≤ ((fun _ : Configuration => (1 : ℝ)) - g) θ := by
    apply (ae_restrict_iff' (hF.2.1 n).measurableSet.compl).mpr
    filter_upwards [hg] with θ hθ hθn
    have hz := hθ (fun hθk => hθn (hF.1 hn hθk))
    change 1 ≤ 1 - g θ
    rw [hz]
    norm_num
  have hb : openCapacity μ (F n)ᶜ ≤ formNormSq μ ((fun _ : Configuration => (1 : ℝ)) - g) := by
    unfold openCapacity
    exact iInf_le_of_le ((fun _ : Configuration => (1 : ℝ)) - g)
      (iInf_le_of_le ⟨(closedDomain_const μ 1).sub hgd, hAdm⟩ le_rfl)
  exact hb.trans_lt hcost

theorem compact_nest_compl_openCapacity_tendsto_zero {μ : Law} (hcl : Closable μ) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ (∀ n, IsCompact (F n)) ∧
      Tendsto (fun n => openCapacity μ (F n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨F, hF, hCompact⟩ := exists_compact_nest_of_closable hcl
  exact ⟨F, hF, hCompact, hF.compl_openCapacity_tendsto_zero⟩

theorem closedDomain_formNormSq_congr_ae {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : ClosedDomain μ f) (hfg : f =ᵐ[(μ : Measure Configuration)] g) :
    ClosedDomain μ g ∧ formNormSq μ g = formNormSq μ f := by
  have hfLp := hf.choose_spec.1
  have hgLp : MemLp g 2 (μ : Measure Configuration) := (memLp_congr_ae hfg).mp hfLp
  obtain ⟨v, hv, he⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mp hf.choose_spec
  have hSame : hfLp.toLp f = hgLp.toLp g := by
    apply Lp.ext
    exact hfLp.coeFn_toLp.trans (hfg.trans hgLp.coeFn_toLp.symm)
  have hGraph : (hgLp.toLp g, v) ∈ closedEnergyHilbertGraph μ := by rwa [hSame] at hv
  have hG : HasClosedEnergy μ g hf.choose :=
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hgLp).mpr ⟨v, hGraph, he⟩
  refine ⟨⟨_, hG⟩, ?_⟩
  rw [formNormSq, formNormSq, closedEnergy_eq_of_hasClosedEnergy hcl hG,
    closedEnergy_eq_of_hasClosedEnergy hcl hf.choose_spec]
  congr 1
  unfold l2DistanceSq
  congr 1
  exact eLpNorm_congr_ae (hfg.symm.sub EventuallyEq.rfl)

theorem exists_borel_quasiContinuous_unit_equilibrium {μ : Law} (hcl : Closable μ)
    (O : Set Configuration) :
    ∃ e : Configuration → ℝ, Measurable e ∧ ClosedDomain μ e ∧ QuasiContinuous μ e ∧
      (∀ θ, e θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration).restrict O, e θ = 1) ∧
      formNormSq μ e = openCapacity μ O := by
  obtain ⟨u, _, hud, hu01, huone, hcost⟩ := exists_unit_openCapacity_minimizer hcl O
  obtain ⟨g, hgm, hug, hgq⟩ := exists_borel_quasiContinuous_version hcl hud
  let e := unitClip ∘ g
  have hue : u =ᵐ[(μ : Measure Configuration)] e := hug.mono fun θ hθ => by
    change u θ = unitClip (g θ)
    rw [← hθ, unitClip_of_mem_Icc (hu01 θ)]
  obtain ⟨hed, heCost⟩ := closedDomain_formNormSq_congr_ae hcl hud hue
  refine ⟨e, lipschitzWith_unitClip.continuous.measurable.comp hgm, hed,
    hgq.comp_continuous lipschitzWith_unitClip.continuous,
    fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩, ?_, heCost.trans hcost⟩
  filter_upwards [ae_restrict_of_ae (s := O) hue, huone] with θ hθ hθone
  exact hθ.symm.trans hθone

end
end CollisionNoncollision
end
