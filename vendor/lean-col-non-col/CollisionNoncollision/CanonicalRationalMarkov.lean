module

public import CollisionNoncollision.CanonicalRationalPast
public import CollisionNoncollision.RationalPathMarginals
public import CollisionNoncollision.RationalSkeletonSupermartingaleForm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Deterministic Markov restart at rational times of the reconstructed
canonical path, including its full real-time past. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal ProbabilityTheory

noncomputable section

theorem measurable_transition_of_markovKernel (P : PathKernel) [IsMarkovKernel P]
    (t : Time) {f : Configuration → ℝ} (hf : Measurable f) : Measurable (transition P t f) := by
  exact ((hf.sumElim measurable_const).comp (measurable_pathEval t)).stronglyMeasurable.integral_kernel.measurable

def RationalDeterministicMarkovAt (P : PathKernel) (θ : Configuration) : Prop :=
  ∀ (r s : ℚ≥0) (A : Set Path), MeasurableSet[pathFiltration (rationalNNReal r)] A →
    ∀ (f : Configuration → ℝ), Measurable f → (∀ γ, f γ ∈ Icc (0 : ℝ) 1) →
      (∫ ω in A, onState f (ω.val (rationalNNReal r + rationalNNReal s)) ∂P θ) =
        ∫ ω in A, onState (transition P (rationalNNReal s) f) (ω.val (rationalNNReal r)) ∂P θ

theorem pathFiltration_le_full (t : Time) : pathFiltration t ≤ (inferInstance : MeasurableSpace Path) :=
  iSup_le fun s => (measurable_pathEval s.val).comap_le

private theorem integral_rationalPath_eq_of_good_past {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) (L : Kernel Configuration (ℚ≥0 → Configuration))
    (θ : Configuration) (hθ : ∀ᵐ ω ∂L θ, CanonicalRationalPathGood F ω)
    {A : Set Path} (hA : MeasurableSet A) {B : Set (ℚ≥0 → Configuration)}
    (hB : MeasurableSet B) (hAB : ∀ ω, CanonicalRationalPathGood F ω →
      (canonicalRationalPath F hF ω ∈ A ↔ ω ∈ B))
    (q : ℚ≥0) {f : Configuration → ℝ} (hf : Measurable f) :
    (∫ ω in A, onState f (ω.val (rationalNNReal q)) ∂canonicalRationalPathKernel hF L θ) =
      ∫ ω in B, f (ω q) ∂L θ := by
  have hm : Measurable (fun ω : Path => onState f (ω.val (rationalNNReal q))) :=
    (hf.sumElim measurable_const).comp (measurable_pathEval (rationalNNReal q))
  rw [canonicalRationalPathKernel, Kernel.map_apply _ (measurable_canonicalRationalPath hF),
    setIntegral_map hA hm.aestronglyMeasurable (measurable_canonicalRationalPath hF).aemeasurable,
    ← integral_indicator (measurable_canonicalRationalPath hF hA), ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [hθ] with ω hω
  by_cases hωB : ω ∈ B
  · have hωA : ω ∈ canonicalRationalPath F hF ⁻¹' A := (hAB ω hω).2 hωB
    rw [indicator_of_mem hωA, indicator_of_mem hωB, canonicalRationalPath_eval hF hω]
    rfl
  · have hωA : ω ∉ canonicalRationalPath F hF ⁻¹' A := fun h => hωB ((hAB ω hω).1 h)
    simp only [indicator_of_notMem hωA, indicator_of_notMem hωB]

theorem quasiEverywhere_canonicalRationalPathKernel_deterministicMarkov
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    (hPath : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, CanonicalRationalPathGood F ω)) :
    QuasiEverywhere μ (RationalDeterministicMarkovAt (canonicalRationalPathKernel hF (rationalMarkovKernel K hCK))) := by
  let L := rationalMarkovKernel K hCK
  let P := canonicalRationalPathKernel hF L
  let M : Set Configuration := {θ | ¬∀ᵐ ω ∂L θ, CanonicalRationalPathGood F ω}
  have hM : MeasurableSet M := by
    have hBad : MeasurableSet {ω | ¬CanonicalRationalPathGood F ω} :=
      (measurableSet_canonicalRationalPathGood hF).compl
    convert (measurableSet_eq_fun (L.measurable_coe hBad)
      (show Measurable (fun _ : Configuration => (0 : ℝ≥0∞)) from measurable_const)).compl using 1
    ext θ
    simp [M, ae_iff]
  have hMcap : capacity μ M = 0 := hPath
  have hAvoid := quasiEverywhere_rationalSkeleton_ae_avoid_capacity_null
    hcl hNcap K hCK h0 hGood hM hMcap
  refine (QuasiEverywhere.and hcl hPath hAvoid).mono ?_
  rintro θ ⟨hθ, hθAvoid⟩ r s A hA f hf h01
  obtain ⟨B, hB, hBA⟩ := exists_rationalPast_event_on_canonical_good hF r hA
  have hAm := pathFiltration_le_full _ A hA
  have hBm := rationalPastFiltration_le r B hB
  have hTrans : Measurable (transition P (rationalNNReal s) f) :=
    measurable_transition_of_markovKernel P _ hf
  rw [← rationalNNReal_add,
    integral_rationalPath_eq_of_good_past hF L θ hθ hAm hBm hBA (r + s) hf,
    integral_rationalPath_eq_of_good_past hF L θ hθ hAm hBm hBA r hTrans,
    integral_rationalMarkovKernel_past_of_mem_Icc K hCK h0 r s θ hf h01 hB]
  apply integral_congr_ae
  filter_upwards [hθAvoid.filter_mono (ae_mono Measure.restrict_le_self)] with ω hω
  have hωr : ∀ᵐ η ∂L (ω r), CanonicalRationalPathGood F η := not_not.mp (hω r)
  have hLaw : (P (ω r)).map (fun η => η.val (rationalNNReal s)) = (K s (ω r)).map Sum.inl := by
    rw [canonicalRationalPathKernel_coordinate hF L (ω r) hωr s]
    have hMap : ((L (ω r)).map (fun η => η s)).map (Sum.inl : Configuration → State) =
      (L (ω r)).map (fun η => Sum.inl (η s)) :=
      Measure.map_map measurable_inl (measurable_pi_apply s)
    exact hMap.symm.trans (congrArg (fun ν : Measure Configuration => ν.map Sum.inl)
      (rationalMarkovKernel_coordinate_law K hCK (ω r) s))
  have hOn : Measurable (onState f) := hf.sumElim measurable_const
  unfold transition
  rw [← integral_map (measurable_pathEval (rationalNNReal s)).aemeasurable hOn.aestronglyMeasurable,
    hLaw, integral_map measurable_inl.aemeasurable hOn.aestronglyMeasurable]
  rfl

end

end CollisionNoncollision

end
