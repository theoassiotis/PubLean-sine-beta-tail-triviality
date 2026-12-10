module

public import CollisionNoncollision.ClosedLocalityScalar

/-! A closed marked gradient vanishes on every level set of its function.
The proof uses the exact common-core graph and scalar shrinking functions. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology ContDiff

noncomputable section

theorem constant_mem_closedMarkedGradientGraph (μ : Law) (c : ℝ) :
    ((memLp_const c : MemLp (fun _ : Configuration => c) 2 (μ : Measure Configuration)).toLp
      (fun _ => c), (0 : Lp ℝ 2 (markedCountingMeasure μ))) ∈ closedMarkedGradientGraph μ := by
  let u : EnergyCore μ := EnergyCore.ofCore ⟨fun _ => c, isCore_const μ c⟩
  have hu : coreToMarkedGradient μ u = 0 := Core.markedGradient_const μ c
  have hm := (coreMarkedGradientGraph μ).le_topologicalClosure (show
    (coreToL2 μ u, coreToMarkedGradient μ u) ∈ coreMarkedGradientGraph μ from ⟨u, rfl⟩)
  have he : coreToL2 μ u = (memLp_const c : MemLp (fun _ : Configuration => c) 2
      (μ : Measure Configuration)).toLp (fun _ => c) := rfl
  rw [← he]
  simpa only [hu, closedMarkedGradientGraph] using hm

/-- Closed gradients vanish at the zero level of their actual function
representative, almost everywhere for the marked counting measure. -/
theorem ae_closedMarkedGradient_eq_zero_on_zero {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : Lp ℝ 2 (markedCountingMeasure μ)}
    (hG : (hf.toLp f, v) ∈ closedMarkedGradientGraph μ) :
    ∀ᵐ z ∂markedCountingMeasure μ, f z.1 = 0 → v z = 0 := by
  obtain ⟨ψ, D, hD1, hs, h0, hbound, hderiv, hψlim, hdlim⟩ :=
    exists_closedLocality_scalar_sequence
  have hfMarked := AEStronglyMeasurable.marked_fst hf.aestronglyMeasurable
  let a (n : ℕ) (z : Configuration × ℝ) := deriv (ψ n) (f z.1)
  let b (z : Configuration × ℝ) : ℝ := if f z.1 = 0 then 1 else 0
  have ha (n : ℕ) : AEStronglyMeasurable (a n) (markedCountingMeasure μ) :=
    ((hs n).continuous_deriv (by simp)).comp_aestronglyMeasurable hfMarked
  have hlimit : ∀ᵐ z ∂markedCountingMeasure μ, Tendsto (fun n => a n z) atTop (𝓝 (b z)) :=
    ae_of_all _ fun z => hdlim (f z.1)
  have hb : AEStronglyMeasurable b (markedCountingMeasure μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop ha hlimit
  have hA (n : ℕ) : ∀ᵐ z ∂markedCountingMeasure μ, |a n z| ≤ D :=
    ae_of_all _ fun z => hderiv n _
  have hB : ∀ᵐ z ∂markedCountingMeasure μ, |b z| ≤ D := ae_of_all _ fun z => by
    by_cases hz : f z.1 = 0
    · simpa [b, hz] using hD1
    · simpa [b, hz] using (show (0 : ℝ) ≤ D from zero_le_one.trans hD1)
  have hGrad := tendsto_boundedMul_fixed ha hb (zero_le_one.trans hD1) hA hB hlimit v
  choose hmem hgraph using fun n => closedMarkedGradientGraph_comp hf hG (hs n) (h0 n) (hderiv n)
  have hL2 : Tendsto (fun n => (hmem n).toLp (ψ n ∘ f)) atTop
      (𝓝 (0 : Lp ℝ 2 (μ : Measure Configuration))) := by
    apply tendsto_toLp_zero_of_lintegral_sq_tendsto
    let F (n : ℕ) (θ : Configuration) := ENNReal.ofReal ((ψ n (f θ)) ^ 2)
    have hm (n : ℕ) : AEMeasurable (F n) (μ : Measure Configuration) :=
      ((hs n).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable.pow_const 2 |>.ennreal_ofReal
    have hfin : (∫⁻ θ, ENNReal.ofReal (f θ ^ 2) ∂(μ : Measure Configuration)) ≠ ⊤ := by
      have hi := hf.integrable_sq
      have hh : (∫⁻ θ, ENNReal.ofReal (f θ ^ 2) ∂(μ : Measure Configuration)) < ⊤ := by
        simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_sq] using hi.2
      exact hh.ne
    have ht := tendsto_lintegral_of_dominated_convergence' (fun θ => ENNReal.ofReal (f θ ^ 2)) hm
      (fun n => ae_of_all _ fun θ => ENNReal.ofReal_le_ofReal
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound n (f θ)) 2)) hfin
      (ae_of_all _ fun θ => ENNReal.tendsto_ofReal ((hψlim (f θ)).pow (2 : ℕ)))
    simpa only [F, Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, lintegral_zero] using ht
  have hFinal : (0, boundedMul b hb D hB v) ∈ closedMarkedGradientGraph μ := by
    apply (isClosed_closedMarkedGradientGraph μ).mem_of_tendsto (hL2.prodMk_nhds hGrad)
    exact Eventually.of_forall hgraph
  have hZero : boundedMul b hb D hB v = 0 :=
    closedMarkedGradientGraph_unique hcl hFinal (closedMarkedGradientGraph μ).zero_mem
  filter_upwards [boundedMul_ae b hb D hB v, Lp.eq_zero_iff_ae_eq_zero.mp hZero] with z hz hz0 hfz
  rw [hz0] at hz
  simpa only [b, hfz, ite_true, one_mul, Pi.zero_apply] using hz.symm

/-- The zero-level statement is invariant under subtracting a constant. -/
theorem ae_closedMarkedGradient_eq_zero_on_level {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : Lp ℝ 2 (markedCountingMeasure μ)}
    (hG : (hf.toLp f, v) ∈ closedMarkedGradientGraph μ) (c : ℝ) :
    ∀ᵐ z ∂markedCountingMeasure μ, f z.1 = c → v z = 0 := by
  have hc : MemLp (fun _ : Configuration => c) 2 (μ : Measure Configuration) := memLp_const c
  have hsub : ((hf.sub hc).toLp (f - fun _ => c), v) ∈ closedMarkedGradientGraph μ := by
    rw [hf.toLp_sub hc]
    have hh := (closedMarkedGradientGraph μ).sub_mem hG (constant_mem_closedMarkedGradientGraph μ c)
    simpa only [Prod.mk_sub_mk, sub_zero] using hh
  exact (ae_closedMarkedGradient_eq_zero_on_zero hcl (hf.sub hc) hsub).mono
    fun z hz h => hz (by simp only [Pi.sub_apply, h, sub_self])

end
end CollisionNoncollision
