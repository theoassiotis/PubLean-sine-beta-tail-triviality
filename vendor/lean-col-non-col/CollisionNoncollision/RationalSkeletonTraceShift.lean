module

public import CollisionNoncollision.RationalSkeletonTrace
public import CollisionNoncollision.ProperTransitionComposition
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Transfer of the zero-time trace to every rational anchor by the exact shift law. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

                                                                         
                                                                           
theorem measurableSet_tendsto_configuration {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → Configuration) (hf : ∀ n, Measurable (f n))
    (g : Ω → Configuration) (hg : Measurable g) :
    MeasurableSet {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))} := by
  obtain ⟨b, hb, _, hBasis⟩ := TopologicalSpace.exists_countable_basis Configuration
  let : Countable b := hb.to_subtype
  have hIff (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) ↔
      ∀ U : b, g ω ∈ U.val → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ω ∈ U.val := by
    rw [hBasis.nhds_hasBasis.tendsto_right_iff]
    constructor
    · intro h U hU
      exact eventually_atTop.mp (h U.val ⟨U.property, hU⟩)
    · intro h U hU
      exact eventually_atTop.mpr (h ⟨U, hU.1⟩ hU.2)
  have hMeas : MeasurableSet {ω | ∀ U : b, g ω ∈ U.val →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ω ∈ U.val} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro U
    apply ((hBasis.isOpen U.property).measurableSet.preimage hg).imp
    simp only [ofPred_exists, ofPred_forall]
    apply MeasurableSet.iUnion
    intro N
    apply MeasurableSet.iInter
    intro n
    by_cases h : N ≤ n
    · have hEq : (⋂ (_ : N ≤ n), {x | f n x ∈ U.val}) = {x | f n x ∈ U.val} := by
        ext x
        simp only [mem_iInter, mem_ofPred_eq, h, true_implies]
      rw [hEq]
      exact (hBasis.isOpen U.property).measurableSet.preimage (hf n)
    · have hEq : (⋂ (_ : N ≤ n), {x | f n x ∈ U.val}) = univ := by
        ext x
        simp only [mem_iInter, mem_ofPred_eq, h, false_implies, mem_univ]
      rw [hEq]
      exact MeasurableSet.univ
  simpa only [hIff] using hMeas

/-- A measurable path event supported by the fresh skeleton law quasi
everywhere remains supported after every rational deterministic shift. -/
theorem quasiEverywhere_rationalSkeleton_ae_shift_event {μ : Law} (hcl : Closable μ)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (hAgree : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ =>
      K q θ = properFormTransitionKernel hcl (q : ℝ≥0) θ))
    {P : Set (ℚ≥0 → Configuration)} (hP : MeasurableSet P)
    (hLaw : QuasiEverywhere μ (fun θ => rationalMarkovKernel K hK θ Pᶜ = 0)) :
    QuasiEverywhere μ (fun θ => ∀ r : ℚ≥0,
      ∀ᵐ ω ∂rationalMarkovKernel K hK θ, rationalMarkovShift r ω ∈ P) := by
  let L := rationalMarkovKernel K hK
  let N : Set Configuration := {η | L η Pᶜ ≠ 0}
  have hN : MeasurableSet N := (measurableSet_eq_fun (L.measurable_coe hP.compl) measurable_const).compl
  have hN0 : (μ : Measure Configuration) N = 0 := ae_of_quasiEverywhere hLaw
  apply QuasiEverywhere.forall_countable hcl
  intro r
  rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ r from zero_le) with h0 | hr
  · subst r
    exact hLaw.mono fun θ hθ => by
      change L θ {ω | ¬rationalMarkovShift 0 ω ∈ P} = 0
      have hZero : rationalMarkovShift (E := Configuration) 0 = id := by
        funext ω s
        simp only [rationalMarkovShift, zero_add, id_eq]
      rw [hZero]
      exact hθ
  · have hAvoid := quasiEverywhere_properFormTransitionKernel_apply_null hcl
      (NNRat.cast_pos.mpr hr) hN hN0
    apply ((hAgree r).and hcl hAvoid).mono
    intro θ hθ
    have hZero : K r θ N = 0 := by rw [hθ.1]; exact hθ.2
    have hAE : ∀ᵐ η ∂K r θ, L η Pᶜ = 0 := hZero
    have hBind : ((K r θ).bind L) Pᶜ = 0 := by
      rw [Measure.bind_apply hP.compl L.aemeasurable]
      exact lintegral_eq_zero_of_ae_eq_zero hAE
    have hMap : ((L θ).map (rationalMarkovShift r)) Pᶜ = 0 := by
      rw [rationalMarkovKernel_shift_law K hK r θ]
      exact hBind
    rw [Measure.map_apply (measurable_rationalMarkovShift r) hP.compl] at hMap
    exact hMap

/-- An almost-sure right-state limit at zero suffices to identify the
right trace at every rational anchor, simultaneously outside one original
capacity-zero exceptional set. -/
theorem quasiEverywhere_rationalSkeleton_all_rational_traces {μ : Law} (hcl : Closable μ)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hAgree : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ =>
      K q θ = properFormTransitionKernel hcl (q : ℝ≥0) θ))
    (q : ℕ → ℚ≥0) (hqpos : ∀ n, 0 < q n)
    (hq : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝 0))
    (Y : Configuration → (ℚ≥0 → Configuration) → Configuration)
    (hLimit : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ,
      Tendsto (fun n => ω (q n)) atTop (𝓝 (Y θ ω)))) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ, ∀ r : ℚ≥0,
      Tendsto (fun n => ω (r + q n)) atTop (𝓝 (ω r))) := by
  let P : Set (ℚ≥0 → Configuration) := {ω | Tendsto (fun n => ω (q n)) atTop (𝓝 (ω 0))}
  have hP : MeasurableSet P := measurableSet_tendsto_configuration
    (fun (n : ℕ) (ω : ℚ≥0 → Configuration) => ω (q n)) (fun n => measurable_pi_apply (q n))
    (fun (ω : ℚ≥0 → Configuration) => ω 0) (measurable_pi_apply 0)
  have hTrace := quasiEverywhere_rationalSkeleton_zero_trace hcl K hK hAgree q hqpos hq Y hLimit
  have hLaw : QuasiEverywhere μ (fun θ => rationalMarkovKernel K hK θ Pᶜ = 0) := by
    apply (hTrace.and hcl hLimit).mono
    intro θ hθ
    change ∀ᵐ ω ∂rationalMarkovKernel K hK θ, ω ∈ P
    filter_upwards [hθ.1, hθ.2, rationalMarkovKernel_starts K hK h0 θ] with ω hY hLim hStart
    change Tendsto (fun n => ω (q n)) atTop (𝓝 (ω 0))
    rw [hY] at hLim
    rw [hStart]
    exact hLim
  have hShift := quasiEverywhere_rationalSkeleton_ae_shift_event hcl K hK hAgree hP hLaw
  exact hShift.mono fun θ hθ => (ae_all_iff.mpr hθ).mono fun ω hω r => by
    simpa only [P, mem_ofPred_eq, rationalMarkovShift, add_zero] using hω r

/-- The state-limit map may be chosen internally from mere almost-sure
existence at zero. No measurability or consistency of that choice is needed. -/
theorem quasiEverywhere_rationalSkeleton_all_rational_traces_of_exists {μ : Law}
    (hcl : Closable μ) (K : ℚ≥0 → Kernel Configuration Configuration)
    [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hAgree : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ =>
      K q θ = properFormTransitionKernel hcl (q : ℝ≥0) θ))
    (q : ℕ → ℚ≥0) (hqpos : ∀ n, 0 < q n)
    (hq : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝 0))
    (hExists : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ,
      ∃ η : Configuration, Tendsto (fun n => ω (q n)) atTop (𝓝 η))) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ, ∀ r : ℚ≥0,
      Tendsto (fun n => ω (r + q n)) atTop (𝓝 (ω r))) := by
  classical
  let Y (_θ : Configuration) (ω : ℚ≥0 → Configuration) : Configuration :=
    if h : ∃ η : Configuration, Tendsto (fun n => ω (q n)) atTop (𝓝 η) then
      h.choose else Classical.choice inferInstance
  apply quasiEverywhere_rationalSkeleton_all_rational_traces hcl K hK h0 hAgree q hqpos hq Y
  exact hExists.mono fun θ hθ => hθ.mono fun ω hω => by
    dsimp only [Y]
    rw [dite_eq_left hω]
    exact hω.choose_spec

/-- Any separately supplied state limits along these shifted sequences
therefore equal the original rational coordinates. -/
theorem quasiEverywhere_rationalSkeleton_limits_eq_coordinates {μ : Law} (hcl : Closable μ)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hAgree : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ =>
      K q θ = properFormTransitionKernel hcl (q : ℝ≥0) θ))
    (q : ℕ → ℚ≥0) (hqpos : ∀ n, 0 < q n)
    (hq : Tendsto (fun n => (q n : ℝ≥0)) atTop (𝓝 0))
    (Z : Configuration → (ℚ≥0 → Configuration) → ℚ≥0 → Configuration)
    (hLimits : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ, ∀ r,
      Tendsto (fun n => ω (r + q n)) atTop (𝓝 (Z θ ω r)))) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ, ∀ r, Z θ ω r = ω r) := by
  have hExists : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hK θ,
      ∃ η : Configuration, Tendsto (fun n => ω (q n)) atTop (𝓝 η)) :=
    hLimits.mono fun θ hθ => hθ.mono fun ω hω =>
      ⟨Z θ ω 0, by simpa only [zero_add] using hω 0⟩
  have hTrace := quasiEverywhere_rationalSkeleton_all_rational_traces_of_exists
    hcl K hK h0 hAgree q hqpos hq hExists
  exact (hLimits.and hcl hTrace).mono fun θ hθ =>
    (hθ.1.and hθ.2).mono fun ω hω r => tendsto_nhds_unique (hω.1 r) (hω.2 r)

end

end CollisionNoncollision

end
