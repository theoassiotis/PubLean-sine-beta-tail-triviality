module

public import CollisionNoncollision.FormSemigroupGraph

/-! Strong convergence of normalized resolvents in the original closed graph. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem closedEnergyHilbertGraph_unique {μ : Law} (hcl : Closable μ)
    {f : ConfigurationL2 μ} {v w : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ)
    (hw : (f, w) ∈ closedEnergyHilbertGraph μ) : v = w := by
  have hsub : (0, v - w) ∈ closedEnergyHilbertGraph μ := by
    simpa using (closedEnergyHilbertGraph μ).sub_mem hv hw
  have hzero : ((MemLp.zero : MemLp (0 : Configuration → ℝ) 2
      (μ : Measure Configuration)).toLp 0, v - w) ∈ closedEnergyHilbertGraph μ := by
    simpa using hsub
  have he := closedEnergy_eq_energyHilbert_norm hcl MemLp.zero hzero
  rw [show closedEnergy μ (0 : Configuration → ℝ) = 0 from closedEnergy_const μ 0] at he
  have hn : ‖v - w‖ ^ 2 = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp he.symm) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - w)]))

def normalizedResolventGradient (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) : EnergyHilbert μ :=
  ((n : ℝ) + 1) • (formResolvent_variational μ
    (by positivity : 0 < (n : ℝ) + 1) f).choose

theorem normalizedResolventGradient_mem (μ : Law) (n : ℕ) (f : ConfigurationL2 μ) :
    (normalizedResolventSequence μ n f, normalizedResolventGradient μ n f) ∈
      closedEnergyHilbertGraph μ :=
  (closedEnergyHilbertGraph μ).smul_mem ((n : ℝ) + 1)
    (formResolvent_variational μ (by positivity : 0 < (n : ℝ) + 1) f).choose_spec.1

theorem normalizedResolventGradient_variational (μ : Law) (n : ℕ) (f : ConfigurationL2 μ)
    {q : ConfigurationL2 μ} {r : EnergyHilbert μ}
    (hqr : (q, r) ∈ closedEnergyHilbertGraph μ) :
    ((n : ℝ) + 1) * ⟪normalizedResolventSequence μ n f, q⟫ +
      ⟪normalizedResolventGradient μ n f, r⟫ = ((n : ℝ) + 1) * ⟪f, q⟫ := by
  have h := (formResolvent_variational μ
    (by positivity : 0 < (n : ℝ) + 1) f).choose_spec.2 q r hqr
  unfold normalizedResolventSequence normalizedResolventGradient
  simp only [smul_apply, real_inner_smul_left,
    real_inner_smul_left (F := EnergyHilbert μ)]
  linear_combination ((n : ℝ) + 1) * h

theorem norm_normalizedResolventGradient_le {μ : Law} (hcl : Closable μ) (n : ℕ)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ‖normalizedResolventGradient μ n f‖ ≤ ‖v‖ := by
  obtain ⟨w, hw, hn⟩ := normalizedResolventSequence_graph_norm_le μ n hv
  rwa [closedEnergyHilbertGraph_unique hcl hw (normalizedResolventGradient_mem μ n f)] at hn

theorem normalizedResolventGradient_cross (μ : Law) (n : ℕ)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ⟪normalizedResolventGradient μ n f, v - normalizedResolventGradient μ n f⟫ =
      ((n : ℝ) + 1) * ‖f - normalizedResolventSequence μ n f‖ ^ 2 := by
  have h := normalizedResolventGradient_variational μ n f
    ((closedEnergyHilbertGraph μ).sub_mem hv (normalizedResolventGradient_mem μ n f))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left]
  linear_combination h

theorem normalizedResolventGradient_tendsto {μ : Law} (hcl : Closable μ)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    Tendsto (fun n => normalizedResolventGradient μ n f) atTop (𝓝 v) := by
  let w := fun n => normalizedResolventGradient μ n f
  have hn : Tendsto (fun n => ‖w n‖) atTop (𝓝 ‖v‖) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      let C := {u : ConfigurationL2 μ | ∃ z : EnergyHilbert μ,
        (u, z) ∈ closedEnergyHilbertGraph μ ∧ ‖z‖ ≤ r}
      have hClosed : IsClosed C := isClosed_exists_graph_norm_le (closedEnergyHilbertGraph μ)
        (isClosed_closedEnergyHilbertGraph μ) r
      have hf : f ∉ C := by
        rintro ⟨z, hz, hb⟩
        rw [closedEnergyHilbertGraph_unique hcl hz hv] at hb
        exact (not_le_of_gt hr) hb
      have hEv := (normalizedResolventSequence_tendsto_apply μ f)
        (hClosed.isOpen_compl.mem_nhds hf)
      filter_upwards [hEv] with n h
      by_contra hle
      exact h ⟨w n, normalizedResolventGradient_mem μ n f, le_of_not_gt hle⟩
    · intro r hr
      exact Eventually.of_forall fun n => (norm_normalizedResolventGradient_le hcl n hv).trans_lt hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hNormSq : Tendsto (fun n => ‖w n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := hn.pow 2
  have hSq : Tendsto (fun n => ‖w n - v‖ ^ 2) atTop (𝓝 0) := by
    have hDiff := (tendsto_const_nhds (x := ‖v‖ ^ 2)).sub hNormSq
    rw [sub_self] at hDiff
    apply squeeze_zero (g := fun n => ‖v‖ ^ 2 - ‖w n‖ ^ 2) (fun n => sq_nonneg _) ?_ hDiff
    intro n
    have hc := normalizedResolventGradient_cross μ n hv
    have hp : 0 ≤ ⟪w n, v - w n⟫ := by rw [hc]; positivity
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hp
    rw [norm_sub_sq_real]
    nlinarith only [hp]
  have hh := hSq.sqrt
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

end

end CollisionNoncollision

end
