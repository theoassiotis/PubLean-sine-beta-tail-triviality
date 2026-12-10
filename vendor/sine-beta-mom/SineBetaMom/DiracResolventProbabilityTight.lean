module

public import SineBetaMom.DiracResolventProbabilitySubsequence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem tendsto_measure_realMark_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {mark : Ω → ℝ} (hMark : AEMeasurable mark μ) :
    Tendsto (fun n : ℕ => μ {ω | (n : ℝ) < mark ω}) atTop (𝓝 0) := by
  let tail (n : ℕ) := {ω | (n : ℝ) < mark ω}
  have hEmpty : (⋂ n, tail n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (mark ω)
    exact (not_lt_of_ge hn) (mem_iInter.mp hω n)
  have hTail := tendsto_measure_iInter_atTop (μ := μ) (s := tail)
    (fun _ => nullMeasurableSet_lt aemeasurable_const hMark)
    (fun i j hij _ω hω => (Nat.cast_le.mpr hij : (i : ℝ) ≤ j).trans_lt hω)
    ⟨0, measure_ne_top μ _⟩
  simpa only [hEmpty, measure_empty, Function.comp_def, tail] using hTail

/-- Pointwise convergence on bounded-envelope indices, after almost-everywhere
local convergence, implies convergence in measure under a tight envelope. -/
theorem tendstoInMeasure_of_countable_controls_tight_envelope
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {error : ℕ → ℕ → Ω → ℝ} {mark : ℕ → Ω → ℝ} {limitMark : Ω → ℝ}
    {value : ℕ → Ω → E} {limit : Ω → E}
    (hError : ∀ j, TendstoInMeasure μ (error j) atTop (fun _ => 0))
    (hMark : ∀ n, AEMeasurable (mark n) μ) (hLimitMark : AEMeasurable limitMark μ)
    (hValue : ∀ n, AEStronglyMeasurable (value n) μ)
    (hLimit : AEStronglyMeasurable limit μ)
    (hTight : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧
      ∀ n, μ {ω | R < mark n ω} ≤ η)
    (hLocal : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => error j (r n) ω) atTop (𝓝 0)) →
      ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂μ, limitMark ω ≤ R →
        Tendsto (fun n => value (r n) ω) (atTop ⊓ 𝓟 {n | mark (r n) ω ≤ R})
          (𝓝 (limit ω))) :
    TendstoInMeasure μ value atTop limit := by
  classical
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨rs, hrs, hErrors⟩ := exists_strictMono_ae_tendsto_zero_of_countable_controls
    (fun j => (hError j).comp hns)
  refine ⟨rs, ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_⟩
  let r := ns ∘ rs
  have hr : Tendsto r atTop atTop := hns.comp hrs.tendsto_atTop
  let δ := η / 2
  let ρ := δ / 2
  have hδ : 0 < δ := ENNReal.div_pos hη.ne' (by simp)
  have hρ : 0 < ρ := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨R₀, hR₀, hTail⟩ := hTight ρ hρ
  obtain ⟨M, hM⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_measure_realMark_tail (μ := μ) hLimitMark) ρ hρ
  let R : ℝ := max R₀ (M : ℝ)
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hMarkTail (n : ℕ) : μ {ω | R < mark n ω} ≤ ρ :=
    (measure_mono fun _ hω => (le_max_left _ _ : R₀ ≤ R).trans_lt hω).trans (hTail n)
  have hLimitTail : μ {ω | R < limitMark ω} ≤ ρ :=
    (measure_mono fun _ hω => (le_max_right _ _ : (M : ℝ) ≤ R).trans_lt hω).trans (hM M le_rfl)
  let good (n : ℕ) := {ω | mark (r n) ω ≤ R ∧ limitMark ω ≤ R}
  let masked (n : ℕ) := (good n).piecewise (value (r n)) limit
  have hMaskedMeas (n : ℕ) : AEStronglyMeasurable (masked n) μ :=
    (hValue (r n)).restrict.piecewise ((nullMeasurableSet_le (hMark (r n)) aemeasurable_const).inter
      (nullMeasurableSet_le hLimitMark aemeasurable_const)) hLimit.restrict
  have hMasked : ∀ᵐ ω ∂μ, Tendsto (fun n => masked n ω) atTop (𝓝 (limit ω)) := by
    filter_upwards [hLocal r hr hErrors R hR] with ω hω
    by_cases hLimitGood : limitMark ω ≤ R
    · rw [EMetric.tendsto_nhds]
      intro e he
      have hNear := eventually_inf_principal.mp (EMetric.tendsto_nhds.mp (hω hLimitGood) e he)
      filter_upwards [hNear] with n hn
      by_cases hnGood : mark (r n) ω ≤ R
      · rw [show masked n ω = value (r n) ω from
          piecewise_eq_of_mem (good n) _ _ (show ω ∈ good n from ⟨hnGood, hLimitGood⟩)]
        exact hn hnGood
      · rw [show masked n ω = limit ω from
          piecewise_eq_of_notMem (good n) _ _ (show ω ∉ good n from fun hg => hnGood hg.1)]
        simpa using he
    · have hEq : (fun n => masked n ω) = fun _ => limit ω := by
        funext n
        exact piecewise_eq_of_notMem (good n) _ _ (show ω ∉ good n from fun hg => hLimitGood hg.2)
      rw [hEq]
      exact tendsto_const_nhds
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_of_tendsto_ae hMaskedMeas hMasked) ε hε) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hInc : {ω | ε ≤ edist (value (r n) ω) (limit ω)} ⊆
      {ω | ε ≤ edist (masked n ω) (limit ω)} ∪
        ({ω | R < mark (r n) ω} ∪ {ω | R < limitMark ω}) := by
    intro ω hω
    by_cases hg : ω ∈ good n
    · exact Or.inl (by simpa only [masked, piecewise_eq_of_mem (good n) (value (r n)) limit hg, mem_ofPred_eq] using hω)
    · right
      by_cases hMarkGood : mark (r n) ω ≤ R
      · exact Or.inr (lt_of_not_ge fun h => hg ⟨hMarkGood, h⟩)
      · exact Or.inl (lt_of_not_ge hMarkGood)
  calc
    _ ≤ μ ({ω | ε ≤ edist (masked n ω) (limit ω)} ∪
        ({ω | R < mark (r n) ω} ∪ {ω | R < limitMark ω})) := measure_mono hInc
    _ ≤ μ {ω | ε ≤ edist (masked n ω) (limit ω)} +
        (μ {ω | R < mark (r n) ω} + μ {ω | R < limitMark ω}) :=
      (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
    _ ≤ δ + (ρ + ρ) := add_le_add (hN n hn) (add_le_add (hMarkTail _) hLimitTail)
    _ = η := by rw [show ρ + ρ = δ from ENNReal.add_halves δ, ENNReal.add_halves η]

end SineBetaMom

end
