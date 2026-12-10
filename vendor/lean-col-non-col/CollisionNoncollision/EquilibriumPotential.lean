module

public import CollisionNoncollision.CoreEnergyHilbert
public import CollisionNoncollision.CapacityBasics
public import CollisionNoncollision.ClosedMarkovProperty
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

                                                                      
                                                                     
                              

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

private theorem isClosed_L2_admissible (μ : Law) (O : Set Configuration) :
    IsClosed {f : Lp ℝ 2 (μ : Measure Configuration) |
      ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f u hf hu
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hfull : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O),
      ∀ j : ℕ, 1 ≤ f (ns j) θ := ae_all_iff.mpr fun j => hf (ns j)
  filter_upwards [hfull, ae_restrict_of_ae hns] with θ hθ ht
  exact ge_of_tendsto ht (Eventually.of_forall hθ)

private theorem convex_L2_admissible (μ : Law) (O : Set Configuration) :
    Convex ℝ {f : Lp ℝ 2 (μ : Measure Configuration) |
      ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ} := by
  intro f hf g hg a b ha hb hab
  filter_upwards [hf, hg, ae_restrict_of_ae (Lp.coeFn_add (a • f) (b • g)),
    ae_restrict_of_ae (Lp.coeFn_smul a f), ae_restrict_of_ae (Lp.coeFn_smul b g)] with θ hθf hθg hadd ha' hb'
  rw [hadd, Pi.add_apply, ha', hb']
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith

private abbrev EquilibriumAmbient (μ : Law) :=
  WithLp 2 (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ)

private def equilibriumGraph (μ : Law) : Submodule ℝ (EquilibriumAmbient μ) :=
  (closedEnergyHilbertGraph μ).comap
    (WithLp.linearEquiv 2 ℝ (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ)).toLinearMap

private theorem isClosed_equilibriumGraph (μ : Law) :
    IsClosed (equilibriumGraph μ : Set (EquilibriumAmbient μ)) :=
  (isClosed_closedEnergyHilbertGraph μ).preimage
    (WithLp.homeomorphProd 2 (Lp ℝ 2 (μ : Measure Configuration)) (EnergyHilbert μ)).continuous

private instance equilibriumGraph_complete (μ : Law) : CompleteSpace (equilibriumGraph μ) :=
  (isClosed_equilibriumGraph μ).completeSpace_coe

private def equilibriumL2 (μ : Law) :
    equilibriumGraph μ →ₗ[ℝ] Lp ℝ 2 (μ : Measure Configuration) :=
  ((LinearMap.fst ℝ (Lp ℝ 2 (μ : Measure Configuration)) (EnergyHilbert μ)).comp
    (WithLp.linearEquiv 2 ℝ (Lp ℝ 2 (μ : Measure Configuration) × EnergyHilbert μ)).toLinearMap).comp
      (equilibriumGraph μ).subtype

private theorem continuous_equilibriumL2 (μ : Law) : Continuous (equilibriumL2 μ) :=
  continuous_fst.comp
    ((WithLp.homeomorphProd 2 (Lp ℝ 2 (μ : Measure Configuration)) (EnergyHilbert μ)).continuous.comp
      continuous_subtype_val)

private theorem equilibriumGraph_hasClosedEnergy (μ : Law) (p : equilibriumGraph μ) :
    HasClosedEnergy μ (equilibriumL2 μ p)
      (ENNReal.ofReal (‖(WithLp.ofLp p.val).2‖ ^ 2)) := by
  apply (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp (equilibriumL2 μ p))).mpr
  refine ⟨(WithLp.ofLp p.val).2, ?_, rfl⟩
  rw [Lp.toLp_coeFn]
  exact p.property

private theorem formNormSq_eq_graph_norm {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : EnergyHilbert μ} (hv : (hf.toLp f, v) ∈ closedEnergyHilbertGraph μ) :
    formNormSq μ f = ENNReal.ofReal
      (‖WithLp.toLp 2 (hf.toLp f, v)‖ ^ 2) := by
  rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl hf hv]
  have hL : l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
    simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
    rw [← Lp.enorm_toLp hf, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hL, WithLp.prod_norm_sq_eq_of_L2,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact add_comm _ _

private theorem formNormSq_equilibriumGraph {μ : Law} (hcl : Closable μ)
    (p : equilibriumGraph μ) :
    formNormSq μ (equilibriumL2 μ p) = ENNReal.ofReal (‖p‖ ^ 2) := by
  have hG : ((Lp.memLp (equilibriumL2 μ p)).toLp (equilibriumL2 μ p),
      (WithLp.ofLp p.val).2) ∈ closedEnergyHilbertGraph μ := by
    rw [Lp.toLp_coeFn]
    exact p.property
  have he : WithLp.toLp 2 (equilibriumL2 μ p, (WithLp.ofLp p.val).2) = p.val := rfl
  simpa only [Lp.toLp_coeFn, he, Submodule.norm_coe] using formNormSq_eq_graph_norm hcl (Lp.memLp (equilibriumL2 μ p)) hG

private theorem exists_min_norm_of_complete_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p ∈ K, ∀ q ∈ K, ‖p‖ ≤ ‖q‖ := by
  obtain ⟨p, hp, hmin⟩ := @exists_norm_eq_iInf_of_complete_convex E inferInstance inferInstance K hne hcomp hconv (0 : E)
  refine ⟨p, hp, fun q hq => ?_⟩
  simp only [zero_sub, norm_neg] at hmin
  rw [hmin]
  have hb : BddBelow (range (fun w : K => ‖(w : E)‖)) :=
    ⟨0, fun _ ⟨w, hw⟩ => hw ▸ norm_nonneg _⟩
  exact ciInf_le hb ⟨q, hq⟩

private theorem exists_equilibriumGraph_minimizer (μ : Law) (O : Set Configuration) :
    ∃ p : equilibriumGraph μ,
      (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ equilibriumL2 μ p θ) ∧
      ∀ q : equilibriumGraph μ,
        (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ equilibriumL2 μ q θ) →
        ‖p‖ ≤ ‖q‖ := by
  let A := {f : Lp ℝ 2 (μ : Measure Configuration) |
    ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ}
  let K := (equilibriumL2 μ) ⁻¹' A
  have hK : IsClosed K := (isClosed_L2_admissible μ O).preimage (continuous_equilibriumL2 μ)
  have hconv : Convex ℝ K := (convex_L2_admissible μ O).linear_preimage (equilibriumL2 μ)
  have hne : K.Nonempty := by
    let c : EnergyCore μ := EnergyCore.ofCore ⟨fun _ => 1, isCore_const μ 1⟩
    let p : equilibriumGraph μ := ⟨WithLp.toLp 2 (coreToL2 μ c, coreToEnergyHilbert μ c),
      (coreEnergyHilbertGraph μ).le_topologicalClosure ⟨c, rfl⟩⟩
    refine ⟨p, ?_⟩
    have hc := ae_restrict_of_ae (s := O) (isCore_const μ 1).2.1.coeFn_toLp
    exact hc.mono fun θ hθ => by change 1 ≤ ((isCore_const μ 1).2.1.toLp (fun _ => 1)) θ; rw [hθ]
  have hcomplete : IsComplete K := hK.isComplete
  obtain ⟨p, hp, hmin⟩ := @exists_min_norm_of_complete_convex (equilibriumGraph μ) inferInstance inferInstance K hne hcomplete hconv
  exact ⟨p, hp, hmin⟩

                                                                          
                                                                         
theorem exists_openCapacity_minimizer {μ : Law} (hcl : Closable μ) (O : Set Configuration) :
    ∃ u : Configuration → ℝ, Measurable u ∧ ClosedDomain μ u ∧
      (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ u θ) ∧
      formNormSq μ u = openCapacity μ O := by
  obtain ⟨p, hp, hmin⟩ := exists_equilibriumGraph_minimizer μ O
  let u : Configuration → ℝ := equilibriumL2 μ p
  have hdom : ClosedDomain μ u := ⟨_, equilibriumGraph_hasClosedEnergy μ p⟩
  have hleast (f : Configuration → ℝ) (hf : ClosedDomain μ f)
      (ha : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ) :
      formNormSq μ u ≤ formNormSq μ f := by
    obtain ⟨e, he⟩ := hf
    obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph he.1).mp he
    let q : equilibriumGraph μ := ⟨WithLp.toLp 2 (he.1.toLp f, v), hv⟩
    have hq : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ equilibriumL2 μ q θ := by
      filter_upwards [ha, ae_restrict_of_ae (s := O) he.1.coeFn_toLp] with θ hθ hrep
      change 1 ≤ (he.1.toLp f) θ
      rwa [hrep]
    rw [formNormSq_equilibriumGraph hcl p, formNormSq_eq_graph_norm hcl he.1 hv]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hmin q hq) 2)
  refine ⟨u, (Lp.stronglyMeasurable (equilibriumL2 μ p)).measurable, hdom, hp, ?_⟩
  apply le_antisymm
  · unfold openCapacity
    exact le_iInf fun f => le_iInf fun hf => hleast f hf.1 hf.2
  · unfold openCapacity
    exact iInf_le_of_le u (iInf_le_of_le ⟨hdom, hp⟩ le_rfl)

/-- A normalized equilibrium potential takes values in `[0,1]` everywhere,
equals one μ-a.e. on the target set, and has exactly the original 1-capacity
as its form norm squared. -/
theorem exists_unit_openCapacity_minimizer {μ : Law} (hcl : Closable μ) (O : Set Configuration) :
    ∃ u : Configuration → ℝ, Measurable u ∧ ClosedDomain μ u ∧
      (∀ θ, u θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), u θ = 1) ∧
      formNormSq μ u = openCapacity μ O := by
  obtain ⟨u, hum, hud, hua, hue⟩ := exists_openCapacity_minimizer hcl O
  let v := unitClip ∘ u
  have hvd : ClosedDomain μ v := hud.unitClip
  have hva : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), v θ = 1 :=
    hua.mono fun θ hθ => unitClip_of_one_le hθ
  refine ⟨v, lipschitzWith_unitClip.continuous.measurable.comp hum, hvd,
    fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩, hva, ?_⟩
  apply le_antisymm
  · exact (formNormSq_unitClip_le hcl hud).trans_eq hue
  · unfold openCapacity
    exact iInf_le_of_le v (iInf_le_of_le ⟨hvd, hva.mono fun θ hθ => hθ.ge⟩ le_rfl)

private theorem inner_eq_zero_of_norm_min_line {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E)
    (hmin : ∀ t : ℝ, ‖p‖ ≤ ‖p + t • q‖) : inner ℝ p q = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hb : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  let a := inner ℝ p q
  let b := ‖q‖ ^ 2
  have hs := pow_le_pow_left₀ (norm_nonneg p) (hmin (-a / b)) 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hs
  have ht : 0 ≤ 2 * (-a / b) * a + (-a / b) ^ 2 * b := by
    dsimp [a, b] at hs ⊢
    nlinarith only [hs]
  have halg : (2 * (-a / b) * a + (-a / b) ^ 2 * b) * b = -(a ^ 2) := by
    have hb' : b ≠ 0 := hb.ne'
    field_simp
    ring
  have hh := mul_nonneg ht hb.le
  rw [halg] at hh
  change a = 0
  nlinarith [sq_nonneg a]

/-- An exact equilibrium minimizer is orthogonal in the original form
pairing to every closed-domain direction vanishing μ-a.e. on `O`. -/
theorem equilibrium_minimizer_orthogonal {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {u v : Configuration → ℝ}
    (hu : ClosedDomain μ u)
    (hua : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ u θ)
    (hue : formNormSq μ u = openCapacity μ O)
    (hv : ClosedDomain μ v)
    (hv0 : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), v θ = 0) :
    energyBilinear μ u v + (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) = 0 := by
  obtain ⟨eu, heu⟩ := hu
  obtain ⟨ev, hev⟩ := hv
  obtain ⟨du, hGu, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph heu.1).mp heu
  obtain ⟨dv, hGv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hev.1).mp hev
  let p : EquilibriumAmbient μ := WithLp.toLp 2 (heu.1.toLp u, du)
  let q : EquilibriumAmbient μ := WithLp.toLp 2 (hev.1.toLp v, dv)
  have hline (t : ℝ) : ‖p‖ ≤ ‖p + t • q‖ := by
    have hLp := heu.1.add (hev.1.const_smul t)
    have hG : (hLp.toLp (u + t • v), du + t • dv) ∈ closedEnergyHilbertGraph μ := by
      rw [heu.1.toLp_add (hev.1.const_smul t), hev.1.toLp_const_smul t]
      exact (closedEnergyHilbertGraph μ).add_mem hGu ((closedEnergyHilbertGraph μ).smul_mem t hGv)
    have hD : ClosedDomain μ (u + t • v) :=
      ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hLp).mpr ⟨_, hG, rfl⟩⟩
    have hA : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ (u + t • v) θ := by
      filter_upwards [hua, hv0] with θ hθ hzero
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzero, mul_zero, add_zero] using hθ
    have hcost : formNormSq μ u ≤ formNormSq μ (u + t • v) := by
      rw [hue]
      exact iInf_le_of_le (u + t • v) (iInf_le_of_le ⟨hD, hA⟩ le_rfl)
    rw [formNormSq_eq_graph_norm hcl heu.1 hGu, formNormSq_eq_graph_norm hcl hLp hG] at hcost
    have hcoord : WithLp.toLp 2 (hLp.toLp (u + t • v), du + t • dv) = p + t • q := by
      rw [heu.1.toLp_add (hev.1.const_smul t), hev.1.toLp_const_smul t]
      rfl
    rw [hcoord] at hcost
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    exact (sq_le_sq₀ (norm_nonneg p) (norm_nonneg _)).mp hh
  have hinner := inner_eq_zero_of_norm_min_line p q hline
  rw [WithLp.prod_inner_apply] at hinner
  rw [energyBilinear_eq_energyHilbert_inner hcl heu.1 hev.1 hGu hGv,
    ← inner_toLp_eq_integral_mul heu.1 hev.1]
  exact (add_comm _ _).trans hinner

                                                                 
                               
theorem exists_equilibriumPotential {μ : Law} (hcl : Closable μ) (O : Set Configuration) :
    ∃ u : Configuration → ℝ, Measurable u ∧ ClosedDomain μ u ∧
      (∀ θ, u θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), u θ = 1) ∧
      formNormSq μ u = openCapacity μ O ∧
      ∀ v : Configuration → ℝ, ClosedDomain μ v →
        (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), v θ = 0) →
        energyBilinear μ u v + (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) = 0 := by
  obtain ⟨u, hm, hd, h01, h1, hcost⟩ := exists_unit_openCapacity_minimizer hcl O
  refine ⟨u, hm, hd, h01, h1, hcost, fun v hv hv0 => ?_⟩
  exact equilibrium_minimizer_orthogonal hcl hd (h1.mono fun θ hθ => hθ.ge) hcost hv hv0

end
end CollisionNoncollision
