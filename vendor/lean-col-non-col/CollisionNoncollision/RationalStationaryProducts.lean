module

public import CollisionNoncollision.RationalFormTransition
public import CollisionNoncollision.RationalMarkovPastMarginal

/-! Stationarity and two-coordinate products for the actual rational
observation law. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

theorem measure_bind_rationalKernel_eq {μ : Law} (hcl : Closable μ)
    {K : ℚ≥0 → Kernel Configuration Configuration}
    (hK : ∀ q : ℚ≥0, K q =ᵐ[(μ : Measure Configuration)] properFormTransitionKernel hcl (rationalNNReal q))
    (q : ℚ≥0) : (μ : Measure Configuration).bind (K q) = (μ : Measure Configuration) := by
  rw [Measure.bind_congr_right (hK q), measure_bind_properFormTransitionKernel_eq]

theorem lintegral_rationalMarkovKernel_two_times {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s) (x : E)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, f (ω r) * g (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ y, f y * (∫⁻ z, g z ∂K s y) ∂K r x := by
  let t : Fin 1 → ℚ≥0 := fun _ => r
  have ht : StrictMono t := by
    intro i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim
  let F (p : (Fin 1 → E) × E) := f (p.1 0) * g p.2
  have hF : Measurable F := (hf.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
    (hg.comp measurable_snd)
  have h := lintegral_rationalMarkovKernel_tuple_future K hK t ht rfl hs x hF
  change (∫⁻ ω, f (ω r) * g (ω (r + s)) ∂rationalMarkovKernel K hK x) =
    (∫⁻ ω, (∫⁻ z, f (ω r) * g z ∂K s (ω r)) ∂rationalMarkovKernel K hK x) at h
  simp_rw [lintegral_const_mul _ hg] at h
  have hmeas : Measurable (fun y => f y * (∫⁻ z, g z ∂K s y)) := hf.mul hg.lintegral_kernel
  rw [← lintegral_map hmeas (measurable_pi_apply r), rationalMarkovKernel_coordinate_law K hK] at h
  exact h

theorem lintegral_mixed_rationalMarkovKernel_two_times {μ : Law}
    {K : ℚ≥0 → Kernel Configuration Configuration} [∀ t, IsMarkovKernel (K t)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (hStationary : ∀ r : ℚ≥0, (μ : Measure Configuration).bind (K r) = (μ : Measure Configuration))
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s)
    {f g : Configuration → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, f (ω r) * g (ω (r + s)) ∂((μ : Measure Configuration).bind (rationalMarkovKernel K hCK))) =
      ∫⁻ y, f y * (∫⁻ z, g z ∂K s y) ∂(μ : Measure Configuration) := by
  let L := rationalMarkovKernel K hCK
  let F (y : Configuration) := f y * (∫⁻ z, g z ∂K s y)
  have hF : Measurable F := hf.mul hg.lintegral_kernel
  have hm : Measurable (fun ω : ℚ≥0 → Configuration => f (ω r) * g (ω (r + s))) :=
    (hf.comp (measurable_pi_apply _)).mul (hg.comp (measurable_pi_apply _))
  rw [Measure.lintegral_bind L.aemeasurable hm.aemeasurable]
  change _ = ∫⁻ y, F y ∂(μ : Measure Configuration)
  conv_rhs => rw [← hStationary r, Measure.lintegral_bind (K r).aemeasurable hF.aemeasurable]
  exact lintegral_congr fun x => lintegral_rationalMarkovKernel_two_times K hCK r hs x hf hg

end

end CollisionNoncollision

end
