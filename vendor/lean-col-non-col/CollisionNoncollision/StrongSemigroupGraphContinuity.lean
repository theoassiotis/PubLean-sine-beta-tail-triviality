module

public import CollisionNoncollision.FormSemigroupGraphDomain

/-! Strong continuity at zero in the exact closed energy graph. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

/-- A graph family converging in L² to a graph point and bounded by that
point's energy norm converges strongly in its energy coordinate. -/
theorem tendsto_energyHilbert_of_graph_norm_le {μ : Law} (hcl : Closable μ)
    {α : Type*} {l : Filter α} {f : α → ConfigurationL2 μ} {w : α → EnergyHilbert μ}
    {u : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (u, v) ∈ closedEnergyHilbertGraph μ)
    (hf : Tendsto f l (𝓝 u))
    (hw : ∀ i, (f i, w i) ∈ closedEnergyHilbertGraph μ)
    (hb : ∀ i, ‖w i‖ ≤ ‖v‖) : Tendsto w l (𝓝 v) := by
  have hNormAdd : ‖v + v‖ = 2 * ‖v‖ := by
    rw [← two_smul ℝ v, norm_smul]
    norm_num
  have hNormSum : Tendsto (fun i => ‖w i + v‖) l (𝓝 (2 * ‖v‖)) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      let C := {z : ConfigurationL2 μ | ∃ q : EnergyHilbert μ,
        (z, q) ∈ closedEnergyHilbertGraph μ ∧ ‖q‖ ≤ r}
      have hClosed : IsClosed C := isClosed_exists_graph_norm_le (closedEnergyHilbertGraph μ)
        (isClosed_closedEnergyHilbertGraph μ) r
      have hu : u + u ∉ C := by
        rintro ⟨q, hq, hn⟩
        rw [closedEnergyHilbertGraph_unique hcl hq ((closedEnergyHilbertGraph μ).add_mem hv hv),
          hNormAdd] at hn
        exact (not_le_of_gt hr) hn
      have hEv := (hf.add (tendsto_const_nhds (x := u))) (hClosed.isOpen_compl.mem_nhds hu)
      filter_upwards [hEv] with i hi
      by_contra hn
      exact hi ⟨w i + v, (closedEnergyHilbertGraph μ).add_mem (hw i) hv, le_of_not_gt hn⟩
    · intro r hr
      exact Eventually.of_forall fun i => ((norm_add_le (w i) v).trans (by linarith [hb i])).trans_lt hr
  have hBound (i : α) : ‖w i - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 - ‖w i + v‖ ^ 2 := by
    have hPow := pow_le_pow_left₀ (norm_nonneg (w i)) (hb i) 2
    have hAdd := norm_add_sq_real (w i) v
    have hSub := norm_sub_sq_real (w i) v
    nlinarith only [hPow, hAdd, hSub]
  have hZero : Tendsto (fun i => 4 * ‖v‖ ^ 2 - ‖w i + v‖ ^ 2) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 4 * ‖v‖ ^ 2)).sub (hNormSum.pow 2)
    have he : 4 * ‖v‖ ^ 2 - (2 * ‖v‖) ^ 2 = 0 := by ring
    rwa [he] at h
  have hSq := squeeze_zero (fun i => sq_nonneg ‖w i - v‖) hBound hZero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hSq.sqrt

/-- The exact closed graph semigroup lifting, using the checked energy contraction. -/
def closedGraphSemigroup (μ : Law) (t : ℝ≥0)
    (p : closedEnergyHilbertGraph μ) : closedEnergyHilbertGraph μ :=
  ⟨(formSemigroup μ t p.val.1, (formSemigroup_graph_norm_le μ t p.property).choose),
    (formSemigroup_graph_norm_le μ t p.property).choose_spec.1⟩

theorem closedGraphSemigroup_fst (μ : Law) (t : ℝ≥0) (p : closedEnergyHilbertGraph μ) :
    (closedGraphSemigroup μ t p).val.1 = formSemigroup μ t p.val.1 := rfl

theorem closedGraphSemigroup_norm_snd_le (μ : Law) (t : ℝ≥0) (p : closedEnergyHilbertGraph μ) :
    ‖(closedGraphSemigroup μ t p).val.2‖ ≤ ‖p.val.2‖ :=
  (formSemigroup_graph_norm_le μ t p.property).choose_spec.2

theorem closedGraphSemigroup_zero {μ : Law} (hcl : Closable μ)
    (p : closedEnergyHilbertGraph μ) : closedGraphSemigroup μ 0 p = p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [closedGraphSemigroup_fst, formSemigroup_zero]
  · apply closedEnergyHilbertGraph_unique hcl
      (f := p.val.1) (w := p.val.2)
    · have h := (closedGraphSemigroup μ 0 p).property
      change ((closedGraphSemigroup μ 0 p).val.1, (closedGraphSemigroup μ 0 p).val.2) ∈
        closedEnergyHilbertGraph μ at h
      simpa only [closedGraphSemigroup_fst, formSemigroup_zero, one_apply_eq_self] using h
    · exact p.property

/-- Strong continuity at zero holds for the actual L² and energy coordinates
together, through all nonnegative real times. -/
theorem tendsto_closedGraphSemigroup_zero {μ : Law} (hcl : Closable μ)
    (p : closedEnergyHilbertGraph μ) :
    Tendsto (fun t : ℝ≥0 => closedGraphSemigroup μ t p) (𝓝 0) (𝓝 p) := by
  apply tendsto_subtype_rng.mpr
  have hF : Tendsto (fun t : ℝ≥0 => formSemigroup μ t p.val.1) (𝓝 0) (𝓝 p.val.1) := by
    simpa only [formSemigroup_zero, one_apply_eq_self] using
      (continuous_formSemigroup_apply μ p.val.1).tendsto 0
  have hG := tendsto_energyHilbert_of_graph_norm_le hcl p.property hF
    (fun t : ℝ≥0 => (closedGraphSemigroup μ t p).property)
    (fun t : ℝ≥0 => closedGraphSemigroup_norm_snd_le μ t p)
  exact hF.prodMk_nhds hG

end

end CollisionNoncollision

end
