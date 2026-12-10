module

public import CollisionNoncollision.CompactContainmentPotentials

/-! Open-set locality of quasi-continuous versions, needed for equilibrium admissibility. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem QuasiContinuous.quasiEverywhere_eq_zero_on_open_of_ae_eq_zero
    {μ : Law} (hcl : Closable μ) {f : Configuration → ℝ} (hf : QuasiContinuous μ f)
    {O : Set Configuration} (hO : IsOpen O)
    (hzero : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, f θ = 0) :
    QuasiEverywhere μ (fun θ => θ ∈ O → f θ = 0) := by
  obtain ⟨F, hF, hfc⟩ := hf
  let B (n : ℕ) := F n ∩ O ∩ {θ | f θ ≠ 0}
  have hzero' : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∈ O → f θ = 0 :=
    (ae_restrict_iff' hO.measurableSet).mp hzero
  have hB (n : ℕ) : capacity μ (B n) = 0 := by
    by_contra hn
    have hpos : 0 < capacity μ (B n) := bot_lt_iff_ne_bot.mpr hn
    obtain ⟨a, ⟨k, hak⟩, had, hcost⟩ := hF.2.2 (fun _ => 1) (closedDomain_const μ 1) _ hpos
    let q := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - a)
    have hqd : ClosedDomain μ q := ((closedDomain_const μ 1).sub had).unitClip
    have hqCost : formNormSq μ q < capacity μ (B n) :=
      (formNormSq_unitClip_le hcl ((closedDomain_const μ 1).sub had)).trans_lt hcost
    let S := F (Max.max n k)
    obtain ⟨V, hV, hVS⟩ := continuousOn_iff'.mp (hfc (Max.max n k)) ({0}ᶜ : Set ℝ)
      isClosed_singleton.isOpen_compl
    have hSub : B n ⊆ V ∩ O := by
      intro θ hθ
      have hθS : θ ∈ F (Max.max n k) := hF.1 (le_max_left _ _) hθ.1.1
      have hθPre : θ ∈ f ⁻¹' ({0}ᶜ : Set ℝ) ∩ F (Max.max n k) :=
        ⟨by simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq] using hθ.2, hθS⟩
      exact ⟨(hVS ▸ hθPre).1, hθ.1.2⟩
    have hAdm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (V ∩ O), 1 ≤ q θ := by
      apply (ae_restrict_iff' (hV.inter hO).measurableSet).mpr
      filter_upwards [hak, hzero'] with θ haθ hzθ hθ
      have hnotS : θ ∉ F (Max.max n k) := by
        intro hθS
        have hh : θ ∈ f ⁻¹' ({0}ᶜ : Set ℝ) ∩ F (Max.max n k) := hVS.symm ▸ ⟨hθ.1, hθS⟩
        have hne : f θ ≠ 0 := by simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq] using hh.1
        exact hne (hzθ hθ.2)
      have ha0 := haθ (fun hθk => hnotS (hF.1 (le_max_right _ _) hθk))
      have hq1 : q θ = 1 := by simp [q, ha0, unitClip]
      exact hq1.ge
    exact (lt_irrefl (capacity μ (B n))) ((capacity_le_closed_test (hV.inter hO) hSub hqd hAdm).trans_lt hqCost)
  have hNull : capacity μ ((⋃ n, F n)ᶜ ∪ ⋃ n, B n) = 0 :=
    capacity_union_eq_zero hcl hF.capacity_compl_iUnion_eq_zero (capacity_iUnion_eq_zero hcl B hB)
  have hSub : {θ | ¬ (θ ∈ O → f θ = 0)} ⊆ (⋃ n, F n)ᶜ ∪ ⋃ n, B n := by
    intro θ hθ
    have hθO : θ ∈ O := by by_contra hh; exact hθ (fun h => (hh h).elim)
    have hne : f θ ≠ 0 := fun hz => hθ (fun _ => hz)
    by_cases hθF : θ ∈ ⋃ n, F n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hθF
      exact Or.inr (mem_iUnion.mpr ⟨n, ⟨hn, hθO⟩, hne⟩)
    · exact Or.inl hθF
  exact le_antisymm ((capacity_mono μ hSub).trans_eq hNull) bot_le

theorem QuasiContinuous.quasiEverywhere_eq_on_open_of_ae_eq {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g)
    {O : Set Configuration} (hO : IsOpen O)
    (hfg : f =ᵐ[(μ : Measure Configuration).restrict O] g) :
    QuasiEverywhere μ (fun θ => θ ∈ O → f θ = g θ) := by
  have hz : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, (f - g) θ = 0 :=
    hfg.mono fun θ hθ => sub_eq_zero.mpr hθ
  exact ((hf.sub hcl hg).quasiEverywhere_eq_zero_on_open_of_ae_eq_zero hcl hO hz).mono
    (fun θ hθ hθO => sub_eq_zero.mp (hθ hθO))

theorem quasiEverywhere_unit_equilibrium_eq_one_on_open {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} (hO : IsOpen O) {e : Configuration → ℝ}
    (heq : QuasiContinuous μ e)
    (heone : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, e θ = 1) :
    QuasiEverywhere μ (fun θ => θ ∈ O → e θ = 1) :=
  heq.quasiEverywhere_eq_on_open_of_ae_eq hcl (quasiContinuous_const μ 1) hO heone

end
end CollisionNoncollision
end
