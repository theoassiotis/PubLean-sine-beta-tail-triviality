module

/- Quasi-continuity comparisons
   between the Sineβ and collision/noncollision interfaces. -/

public import SineBetaTailTriviality.Companion.TailCoreCapacityBridge
public import CollisionNoncollision.CompactContainmentPotentials

@[expose] public section

/-! Equivalence between epsilon-open and form-nest quasi-continuity. -/

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

theorem tail_quasiContinuous_of_receiving {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : QuasiContinuous μ f) :
    SineBetaTailTriviality.QuasiContinuous μ f := by
  obtain ⟨F, hF, hCont⟩ := hf
  intro ε hε
  obtain ⟨n, hn⟩ := (hF.compl_openCapacity_tendsto_zero.eventually (gt_mem_nhds hε)).exists
  refine ⟨(F n)ᶜ, (hF.2.1 n).isOpen_compl, ?_, ?_⟩
  · rw [tail_capacity_eq_receiving μ hcl]
    exact (iInf_le_of_le (F n)ᶜ (iInf_le_of_le
      ⟨(hF.2.1 n).isOpen_compl, Subset.rfl⟩ le_rfl)).trans_lt hn
  · simpa only [compl_compl] using hCont n

theorem receiving_quasiContinuous_of_tail {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : SineBetaTailTriviality.QuasiContinuous μ f) :
    QuasiContinuous μ f := by
  let δ (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ (n : ℕ) : 0 < δ n := ENNReal.ofReal_pos.mpr (by positivity)
  choose O hOpen hSmall hCont using fun n => hf (δ n) (hδ n)
  have hRec (n : ℕ) : capacity μ (O n) < δ n := by
    rw [← tail_capacity_eq_receiving μ hcl]
    exact hSmall n
  choose V u hV hOV hDom h01 hAdm hCost using
    fun n => exists_unitClip_test_of_capacity_lt hcl (hRec n)
  let F := accumulate (fun n => (O n)ᶜ)
  have hClosed (n : ℕ) : IsClosed (F n) := by
    induction n with
    | zero => simpa [F, accumulate] using (hOpen 0).isClosed_compl
    | succ n ih =>
      rw [show F (n + 1) = F n ∪ (O (n + 1))ᶜ from accumulate_succ _ n]
      exact ih.union (hOpen (n + 1)).isClosed_compl
  have hContinuous (n : ℕ) : ContinuousOn f (F n) := by
    induction n with
    | zero => simpa [F, accumulate] using hCont 0
    | succ n ih =>
      rw [show F (n + 1) = F n ∪ (O (n + 1))ᶜ from accumulate_succ _ n]
      exact ih.union_of_isClosed (hCont (n + 1)) (hClosed n) (hOpen (n + 1)).isClosed_compl
  have hBound : Tendsto δ atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [ENNReal.ofReal_zero] using h
  have hCostZero : Tendsto (fun n => formNormSq μ (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => (hCost n).le)
  refine ⟨F, isNest_of_unit_form_tests hcl monotone_accumulate hClosed u hDom h01 ?_ hCostZero,
    hContinuous⟩
  intro n
  have hGlobal := (ae_restrict_iff' (hV n).measurableSet).mp (hAdm n)
  filter_upwards [hGlobal] with θ hθ hθF
  have hθO : θ ∈ O n := by
    by_contra hh
    exact hθF (subset_accumulate hh)
  exact le_antisymm (h01 n θ).2 (hθ (hOV n hθO))

theorem tail_quasiContinuous_iff_receiving {μ : Law} (hcl : Closable μ)
    (f : Configuration → ℝ) :
    SineBetaTailTriviality.QuasiContinuous μ f ↔ QuasiContinuous μ f :=
  ⟨receiving_quasiContinuous_of_tail hcl, tail_quasiContinuous_of_receiving hcl⟩

end

end CollisionNoncollision

end
