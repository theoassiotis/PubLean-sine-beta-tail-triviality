module

public import CollisionNoncollision.LocalizedGradientL2

                                                                            
                                      

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

/-- The exact common core and its canonical abstract energy vector form a
linear graph in the product of the configuration and energy Hilbert spaces. -/
def coreMarkedGradientGraph (μ : Law) :
    Submodule ℝ (Lp ℝ 2 (μ : Measure Configuration) × Lp ℝ 2 (markedCountingMeasure μ)) :=
  LinearMap.range ((coreToL2 μ).prod (coreToMarkedGradient μ))

/-- Closure of the exact common-core graph. -/
def closedMarkedGradientGraph (μ : Law) :
    Submodule ℝ (Lp ℝ 2 (μ : Measure Configuration) × Lp ℝ 2 (markedCountingMeasure μ)) :=
  (coreMarkedGradientGraph μ).topologicalClosure

theorem isClosed_closedMarkedGradientGraph (μ : Law) :
    IsClosed (↑(closedMarkedGradientGraph μ) : Set (Lp ℝ 2 (μ : Measure Configuration) × Lp ℝ 2 (markedCountingMeasure μ))) :=
  (coreMarkedGradientGraph μ).isClosed_topologicalClosure

                                                                         
theorem mem_closedMarkedGradientGraph_iff {μ : Law}
    {f : Lp ℝ 2 (μ : Measure Configuration)} {v : Lp ℝ 2 (markedCountingMeasure μ)} :
    (f, v) ∈ closedMarkedGradientGraph μ ↔ ∃ u : ℕ → EnergyCore μ,
      Tendsto (fun j => coreToL2 μ (u j)) atTop (𝓝 f) ∧
      Tendsto (fun j => coreToMarkedGradient μ (u j)) atTop (𝓝 v) := by
  change (f, v) ∈ closure (Set.range (fun u : EnergyCore μ =>
    (coreToL2 μ u, coreToMarkedGradient μ u))) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z, hz, hT⟩
    choose u hu using hz
    refine ⟨u, ?_, ?_⟩
    · simpa only [Function.comp_def, ← hu] using (continuous_fst.tendsto (f, v)).comp hT
    · simpa only [Function.comp_def, ← hu] using (continuous_snd.tendsto (f, v)).comp hT
  · rintro ⟨u, hf, hv⟩
    exact ⟨fun j => (coreToL2 μ (u j), coreToMarkedGradient μ (u j)),
      fun j => mem_range_self (u j), hf.prodMk_nhds hv⟩



theorem markedGradient_energyCauchy_of_tendsto {μ : Law} (u : ℕ → Core μ)
    {v : Lp ℝ 2 (markedCountingMeasure μ)}
    (hv : Tendsto (fun n => (u n).markedGradient) atTop (𝓝 v)) : EnergyCauchy μ u := by
  intro ε hε
  have hδ : 0 < min ε (1 : ℝ≥0∞) := lt_min hε zero_lt_one
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.mp hv.cauchySeq _ hδ
  refine ⟨k, fun m n hm hn => ?_⟩
  have hD := hk m hm n hn
  let d := edist (u m).markedGradient (u n).markedGradient
  have hd1 : d ≤ 1 := hD.le.trans (min_le_right _ _)
  calc
    preEnergy μ ((u m).val - (u n).val) ≤
      2 * preEnergy μ ((u m).val - (u n).val) := le_mul_of_one_le_left' (by norm_num)
    _ = d ^ 2 := ((u m).edist_markedGradient_sq (u n)).symm
    _ ≤ d := by rw [pow_two]; exact (mul_le_mul_right hd1 d).trans_eq (mul_one d)
    _ < ε := hD.trans_le (min_le_left _ _)

/-- The actual sequential closure and marked L² graph agree, with factor 1/2. -/
theorem hasClosedEnergy_iff_closedMarkedGradientGraph {μ : Law}
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration)) {e : ℝ≥0∞} :
    HasClosedEnergy μ f e ↔ ∃ v : Lp ℝ 2 (markedCountingMeasure μ),
      (hf.toLp f, v) ∈ closedMarkedGradientGraph μ ∧
        e = ENNReal.ofReal (‖v‖ ^ 2 / 2) := by
  constructor
  · rintro ⟨_, _, u, huf, hu, hE⟩
    obtain ⟨v, hv⟩ := exists_markedGradient_tendsto_of_energy_cauchy u hu
    let w : ℕ → EnergyCore μ := fun j => EnergyCore.ofCore (u j)
    have hwf := (approximatesL2_iff_coreToL2_tendsto w hf).mp huf
    have hnorm : Tendsto (fun j => preEnergy μ (u j).val) atTop
        (𝓝 (ENNReal.ofReal (‖v‖ ^ 2 / 2))) := by
      simpa only [Core.preEnergy_eq_markedGradient_norm] using
        ENNReal.tendsto_ofReal (((hv.norm).pow (2 : ℕ)).div_const 2)
    exact ⟨v, mem_closedMarkedGradientGraph_iff.mpr ⟨w, hwf, hv⟩,
      tendsto_nhds_unique hE hnorm⟩
  · rintro ⟨v, hG, rfl⟩
    obtain ⟨u, huf, hv⟩ := mem_closedMarkedGradientGraph_iff.mp hG
    let w : ℕ → Core μ := fun j => (u j).toCore
    have hv' : Tendsto (fun n => (w n).markedGradient) atTop (𝓝 v) := hv
    refine ⟨hf, ENNReal.ofReal_lt_top, w,
      (approximatesL2_iff_coreToL2_tendsto u hf).mpr huf,
      markedGradient_energyCauchy_of_tendsto w hv', ?_⟩
    simp_rw [Core.preEnergy_eq_markedGradient_norm]
    exact ENNReal.tendsto_ofReal (((hv'.norm).pow (2 : ℕ)).div_const 2)

theorem closedEnergy_eq_markedGradient_norm {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : Lp ℝ 2 (markedCountingMeasure μ)}
    (hG : (hf.toLp f, v) ∈ closedMarkedGradientGraph μ) :
    closedEnergy μ f = ENNReal.ofReal (‖v‖ ^ 2 / 2) :=
  closedEnergy_eq_of_hasClosedEnergy hcl
    ((hasClosedEnergy_iff_closedMarkedGradientGraph hf).mpr ⟨v, hG, rfl⟩)

                                                                                 
theorem energyBilinear_eq_markedGradient_inner {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hg : MemLp g 2 (μ : Measure Configuration))
    {v w : Lp ℝ 2 (markedCountingMeasure μ)}
    (hF : (hf.toLp f, v) ∈ closedMarkedGradientGraph μ)
    (hG : (hg.toLp g, w) ∈ closedMarkedGradientGraph μ) :
    energyBilinear μ f g = inner ℝ v w / 2 := by
  have hAdd : ((hf.add hg).toLp (f + g), v + w) ∈ closedMarkedGradientGraph μ := by
    rw [hf.toLp_add hg]
    exact (closedMarkedGradientGraph μ).add_mem hF hG
  have hSub : ((hf.sub hg).toLp (f - g), v - w) ∈ closedMarkedGradientGraph μ := by
    rw [hf.toLp_sub hg]
    exact (closedMarkedGradientGraph μ).sub_mem hF hG
  rw [energyBilinear, closedEnergy_eq_markedGradient_norm hcl (hf.add hg) hAdd,
    closedEnergy_eq_markedGradient_norm hcl (hf.sub hg) hSub,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm w v]
  ring

/-- Closability makes the marked graph single-valued. -/
theorem closedMarkedGradientGraph_unique {μ : Law} (hcl : Closable μ)
    {f : Lp ℝ 2 (μ : Measure Configuration)} {v w : Lp ℝ 2 (markedCountingMeasure μ)}
    (hv : (f, v) ∈ closedMarkedGradientGraph μ)
    (hw : (f, w) ∈ closedMarkedGradientGraph μ) : v = w := by
  have hsub : (0, v - w) ∈ closedMarkedGradientGraph μ := by
    have he : (f, v) - (f, w) = (0, v - w) := by ext <;> simp
    rw [← he]
    exact (closedMarkedGradientGraph μ).sub_mem hv hw
  have hzero : ((MemLp.zero : MemLp (0 : Configuration → ℝ) 2 (μ : Measure Configuration)).toLp 0,
      v - w) ∈ closedMarkedGradientGraph μ := by simpa using hsub
  have he := closedEnergy_eq_markedGradient_norm hcl MemLp.zero hzero
  rw [show closedEnergy μ (0 : Configuration → ℝ) = 0 from closedEnergy_const μ 0] at he
  have hnorm : ‖v - w‖ ^ 2 / 2 = 0 := by
    exact le_antisymm ((ENNReal.ofReal_eq_zero.mp he.symm)) (by positivity)
  have hn : ‖v - w‖ = 0 := by nlinarith [sq_nonneg ‖v - w‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end
end CollisionNoncollision
