module

/- Core, closed-energy and capacity comparisons
   between the Sineβ and collision/noncollision interfaces. -/

public import SineBetaTailTriviality.Companion.TailIrreducibilityBridge

@[expose] public section

/-! Exact comparison of the smooth-local cores
and their closed-energy graphs. -/

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

theorem isLocalSmooth_of_tail_smoothLocal {f : Configuration → ℝ}
    (hf : SineBetaTailTriviality.SmoothLocal f) : IsLocalSmooth f := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr, hfr⟩ := hf.2.1
    refine ⟨r, hr, ?_⟩
    rw [SineBetaTailTriviality.regionSigma_eq_comap measurableSet_Ioo] at hfr
    exact hfr
  · obtain ⟨M, hM⟩ := hf.1.exists_norm_le
    exact ⟨M, fun θ => by simpa only [Real.norm_eq_abs] using hM (f θ) (mem_range_self θ)⟩
  · intro r hr η n
    have h := hf.2.2 r hr (exterior r η)
      (η.restrict_inside (measurableSet_window r).compl) n
    have hSet : windowTuples r n = {x | ∀ i, x i ∈ Ioo (-r) r} := by
      ext x
      simp only [windowTuples, window, Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    rw [hSet]
    exact h

theorem isLocalSmooth_iff_tail_smoothLocal (f : Configuration → ℝ) :
    IsLocalSmooth f ↔ SineBetaTailTriviality.SmoothLocal f :=
  ⟨tail_smoothLocal_of_isLocalSmooth, isLocalSmooth_of_tail_smoothLocal⟩

def tailCoreToCore {μ : Law} (f : SineBetaTailTriviality.CoreFunction μ) : Core μ :=
  ⟨f.toFun, isLocalSmooth_of_tail_smoothLocal f.smoothLocal, f.memL2, by
    rw [← tail_preEnergy_eq_receiving (isLocalSmooth_of_tail_smoothLocal f.smoothLocal)]
    exact f.finiteEnergy⟩

theorem tail_closedEnergyGraph_of_hasClosedEnergy {μ : Law}
    {f : Configuration → ℝ} {e : ℝ≥0∞} (hf : HasClosedEnergy μ f e) :
    SineBetaTailTriviality.ClosedEnergyGraph μ (hf.1.toLp f) e.toReal := by
  obtain ⟨u, hu, hCauchy, hE⟩ := hf.2.2
  refine ⟨fun n => coreToTailCore (u n), ?_, ?_, ?_⟩
  · exact (approximatesL2_iff_coreToL2_tendsto (fun n => EnergyCore.ofCore (u n)) hf.1).mp hu
  · intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    change SineBetaTailTriviality.preEnergy μ ((u m).val - (u n).val) < ε
    rw [tail_preEnergy_eq_receiving ((u m).property.1.sub (u n).property.1)]
    exact hN m n hm hn
  · have hReal := (ENNReal.tendsto_toReal hf.2.1.ne).comp hE
    change Tendsto (fun n => (SineBetaTailTriviality.preEnergy μ (u n).val).toReal) atTop (𝓝 e.toReal)
    simp_rw [tail_preEnergy_eq_receiving (u _).property.1]
    exact hReal

theorem hasClosedEnergy_of_tail_closedEnergyGraph {μ : Law}
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) {e : ℝ}
    (_he : 0 ≤ e) (hf : SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e) :
    HasClosedEnergy μ f (ENNReal.ofReal e) := by
  obtain ⟨u, hu, hCauchy, hE⟩ := hf
  let v : ℕ → Core μ := fun n => tailCoreToCore (u n)
  refine ⟨hfLp, ENNReal.ofReal_lt_top, v, ?_, ?_, ?_⟩
  · exact (approximatesL2_iff_coreToL2_tendsto (fun n => EnergyCore.ofCore (v n)) hfLp).mpr hu
  · intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    change preEnergy μ ((u m).toFun - (u n).toFun) < ε
    rw [← tail_preEnergy_eq_receiving ((isLocalSmooth_of_tail_smoothLocal (u m).smoothLocal).sub
      (isLocalSmooth_of_tail_smoothLocal (u n).smoothLocal))]
    exact hN m n hm hn
  · have hLim := ENNReal.tendsto_ofReal hE
    convert hLim using 1
    funext n
    rw [ENNReal.ofReal_toReal (u n).finiteEnergy.ne]
    change preEnergy μ (u n).toFun = SineBetaTailTriviality.preEnergy μ (u n).toFun
    exact (tail_preEnergy_eq_receiving (isLocalSmooth_of_tail_smoothLocal (u n).smoothLocal)).symm

theorem tail_closedEnergyGraph_nonneg {μ : Law} {f : SineBetaTailTriviality.L2 μ} {e : ℝ}
    (hf : SineBetaTailTriviality.ClosedEnergyGraph μ f e) : 0 ≤ e := by
  obtain ⟨u, _, _, hE⟩ := hf
  exact ge_of_tendsto hE (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)

theorem tail_closedEnergyGraph_iff_hasClosedEnergy {μ : Law}
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) {e : ℝ} :
    SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e ↔
      0 ≤ e ∧ HasClosedEnergy μ f (ENNReal.ofReal e) := by
  constructor
  · intro h
    have he := tail_closedEnergyGraph_nonneg h
    exact ⟨he, hasClosedEnergy_of_tail_closedEnergyGraph hfLp he h⟩
  · rintro ⟨he, hf⟩
    have h := tail_closedEnergyGraph_of_hasClosedEnergy hf
    simpa only [ENNReal.toReal_ofReal he] using h

theorem hasClosedEnergy_iff_tail_closedEnergyGraph {μ : Law}
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) {e : ℝ≥0∞} :
    HasClosedEnergy μ f e ↔ e ≠ ⊤ ∧
      SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e.toReal := by
  constructor
  · intro h
    exact ⟨h.2.1.ne, tail_closedEnergyGraph_of_hasClosedEnergy h⟩
  · rintro ⟨he, hf⟩
    have h := hasClosedEnergy_of_tail_closedEnergyGraph hfLp ENNReal.toReal_nonneg hf
    rwa [ENNReal.ofReal_toReal he] at h

theorem closedDomain_iff_tail_closedEnergyGraph {μ : Law}
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    ClosedDomain μ f ↔ ∃ e : ℝ, SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.toReal, tail_closedEnergyGraph_of_hasClosedEnergy he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, hasClosedEnergy_of_tail_closedEnergyGraph hfLp (tail_closedEnergyGraph_nonneg he) he⟩

theorem closedEnergy_eq_of_tail_closedEnergyGraph {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) {e : ℝ}
    (hf : SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e) :
    closedEnergy μ f = ENNReal.ofReal e :=
  closedEnergy_eq_of_hasClosedEnergy hcl
    (hasClosedEnergy_of_tail_closedEnergyGraph hfLp (tail_closedEnergyGraph_nonneg hf) hf)

theorem formNormSq_eq_tail_graph_cost {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration)) {e : ℝ}
    (hf : SineBetaTailTriviality.ClosedEnergyGraph μ (hfLp.toLp f) e) :
    formNormSq μ f = ENNReal.ofReal (e + ‖hfLp.toLp f‖ ^ 2) := by
  have he := tail_closedEnergyGraph_nonneg hf
  have hHas := hasClosedEnergy_of_tail_closedEnergyGraph hfLp he hf
  rw [formNormSq, closedEnergy_eq_of_hasClosedEnergy hcl hHas,
    l2DistanceSq_zero_eq_ofReal_norm hfLp, ENNReal.ofReal_add he (sq_nonneg _)]

/-- Both capacities take the infimum over the same closed form and exactly
the same almost-everywhere open-set admissibility constraint. -/
theorem tail_openCapacity_eq_receiving (μ : Law) (hcl : Closable μ) (O : Set Configuration) :
    SineBetaTailTriviality.openCapacity μ O = openCapacity μ O := by
  apply le_antisymm
  · apply le_iInf
    intro f
    apply le_iInf
    intro hadm
    have hf := hadm.1.choose_spec
    have hGraph := tail_closedEnergyGraph_of_hasClosedEnergy hf
    have hAdm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ hf.1.toLp f θ := by
      filter_upwards [hadm.2, hf.1.coeFn_toLp.restrict] with θ hθ hrep
      rwa [hrep]
    calc
      SineBetaTailTriviality.openCapacity μ O ≤
          ENNReal.ofReal (hadm.1.choose.toReal + ‖hf.1.toLp f‖ ^ 2) :=
        iInf_le_of_le (hf.1.toLp f) (iInf_le_of_le hadm.1.choose.toReal
          (iInf_le_of_le hGraph (iInf_le_of_le hAdm le_rfl)))
      _ = formNormSq μ f := (formNormSq_eq_tail_graph_cost hcl hf.1 hGraph).symm
  · apply le_iInf
    intro f
    apply le_iInf
    intro e
    apply le_iInf
    intro hGraph
    apply le_iInf
    intro hAdm
    have hGraph' : SineBetaTailTriviality.ClosedEnergyGraph μ
        ((Lp.memLp f).toLp (f : Configuration → ℝ)) e := by rwa [Lp.toLp_coeFn]
    have hHas := hasClosedEnergy_of_tail_closedEnergyGraph (Lp.memLp f)
      (tail_closedEnergyGraph_nonneg hGraph) hGraph'
    calc
      openCapacity μ O ≤ formNormSq μ (f : Configuration → ℝ) :=
        iInf_le_of_le (f : Configuration → ℝ) (iInf_le_of_le ⟨⟨_, hHas⟩, hAdm⟩ le_rfl)
      _ = ENNReal.ofReal (e + ‖f‖ ^ 2) := by
        simpa only [Lp.toLp_coeFn] using formNormSq_eq_tail_graph_cost hcl (Lp.memLp f) hGraph'

theorem tail_capacity_eq_receiving (μ : Law) (hcl : Closable μ) (A : Set Configuration) :
    SineBetaTailTriviality.capacity μ A = capacity μ A := by
  apply le_antisymm
  · apply le_iInf
    intro O
    apply le_iInf
    intro hO
    rw [← tail_openCapacity_eq_receiving μ hcl O]
    exact iInf_le_of_le O (iInf_le_of_le hO.1 (iInf_le_of_le hO.2 le_rfl))
  · apply le_iInf
    intro O
    apply le_iInf
    intro hOpen
    apply le_iInf
    intro hSub
    rw [tail_openCapacity_eq_receiving μ hcl O]
    exact iInf_le_of_le O (iInf_le_of_le ⟨hOpen, hSub⟩ le_rfl)

theorem tail_quasiEverywhere_iff_receiving {μ : Law} (hcl : Closable μ)
    (p : Configuration → Prop) :
    SineBetaTailTriviality.QuasiEverywhere μ p ↔ QuasiEverywhere μ p := by
  rw [SineBetaTailTriviality.QuasiEverywhere, QuasiEverywhere, tail_capacity_eq_receiving μ hcl]

end

end CollisionNoncollision

end
