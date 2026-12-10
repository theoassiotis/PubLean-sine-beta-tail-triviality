module

public import SineBetaMom.CountableObservationCoupling
public import SineBetaMom.ProbabilityRecouplingBasis
public import SineBetaMom.ProbabilityRecouplingUniform

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace SineBetaMom

/-- Coded cell-mass convergence is sufficient to recouple a sequence of
observations and its limit, preserving the full law of each source row. -/
theorem exists_coupled_realizations_of_binaryPrefixMasses
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} (B : ProbabilityRecouplingBalls E ν)
    {W : Option ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    [∀ i, StandardBorelSpace (W i)] [∀ i, Nonempty (W i)]
    (μ : (i : Option ℕ) → Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (i : Option ℕ) → W i → E) (hX : ∀ i, Measurable (X i))
    (hMass : ∀ p,
      Tendsto (fun n : ℕ => ((μ (some n)).map (probabilityRecouplingCode B ∘ X (some n))).real
        (binaryPrefixCell p)) atTop
        (𝓝 (((μ none).map (probabilityRecouplingCode B ∘ X none)).real (binaryPrefixCell p)))) :
    ∃ ξ : Measure (ℝ × ((i : Option ℕ) → W i)), IsProbabilityMeasure ξ ∧
      (∀ i, MeasurePreserving (fun p => p.2 i) ξ (μ i)) ∧
      ∀ᵐ p ∂ξ, Tendsto (fun n : ℕ => X (some n) (p.2 (some n))) atTop
        (𝓝 (X none (p.2 none))) := by
  let F (i : Option ℕ) := probabilityRecouplingCode B ∘ X i
  have hF (i : Option ℕ) : Measurable (F i) := (measurable_probabilityRecouplingCode B).comp (hX i)
  let η (i : Option ℕ) := (μ i).map (F i)
  let : ∀ i, IsProbabilityMeasure (η i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hF i).aemeasurable).mpr inferInstance
  obtain ⟨ξ,hProb,hBase,hRows,hObs⟩ := exists_countableObservationCoupling
    probabilityRecouplingUniformLaw μ (Z := fun i => sampledBinaryCode (η i)) (X := F)
    (fun i => measurable_sampledBinaryCode (η i)) hF (fun i => map_sampledBinaryCode (η i))
  have hCode := ae_sampledBinaryCode_prefix_eventually_eq (fun n => η (some n)) (η none) hMass
  refine ⟨ξ,hProb,hRows,?_⟩
  filter_upwards [hBase.quasiMeasurePreserving.ae hCode,hObs] with p hStable hp
  apply tendsto_of_probabilityRecouplingCodes B
  intro k
  filter_upwards [hStable k] with n hn
  change binaryPrefix (F (some n) (p.2 (some n))) k = binaryPrefix (F none (p.2 none)) k
  rw [← hp (some n), ← hp none]
  exact hn

/-- A sequence converging in probability has law-preserving copies on one
probability space which converge almost surely along the full sequence. -/
theorem exists_coupled_copies_of_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hfg : TendstoInMeasure μ f atTop g) :
    ∃ ξ : Measure (ℝ × (Option ℕ → E)), IsProbabilityMeasure ξ ∧
      (∀ n, MeasurePreserving (fun p => p.2 (some n)) ξ (μ.map (f n))) ∧
      MeasurePreserving (fun p => p.2 none) ξ (μ.map g) ∧
      ∀ᵐ p ∂ξ, Tendsto (fun n : ℕ => p.2 (some n)) atTop (𝓝 (p.2 none)) := by
  let Y (i : Option ℕ) : Ω → E := i.elim g f
  have hY (i : Option ℕ) : Measurable (Y i) := by cases i with
    | none => exact hg
    | some n => exact hf n
  let ρ (i : Option ℕ) := μ.map (Y i)
  let : ∀ i, IsProbabilityMeasure (ρ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  obtain ⟨B⟩ := exists_probabilityRecouplingBalls (μ.map g)
  obtain ⟨ξ,hProb,hRow,hLim⟩ := exists_coupled_realizations_of_binaryPrefixMasses B
    (W := fun _ => E) ρ (fun _ => id) (fun _ => measurable_id)
    (fun p => tendsto_real_binaryPrefixCell_of_tendstoInMeasure hf hg hfg B p)
  exact ⟨ξ,hProb,fun n => hRow (some n),hRow none,hLim⟩

/-- When the original sample space is standard Borel, the recoupling
preserves the original samples themselves. -/
theorem exists_coupled_samples_of_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hfg : TendstoInMeasure μ f atTop g) :
    ∃ ξ : Measure (ℝ × (Option ℕ → Ω)), IsProbabilityMeasure ξ ∧
      (∀ i : Option ℕ, MeasurePreserving (fun p => p.2 i) ξ μ) ∧
      ∀ᵐ p ∂ξ, Tendsto (fun n : ℕ => f n (p.2 (some n))) atTop (𝓝 (g (p.2 none))) := by
  let : Nonempty E := ‹Nonempty Ω›.map g
  let : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  obtain ⟨B⟩ := exists_probabilityRecouplingBalls (μ.map g)
  let Y (i : Option ℕ) : Ω → E := i.elim g f
  have hY (i : Option ℕ) : Measurable (Y i) := by cases i with
    | none => exact hg
    | some n => exact hf n
  refine exists_coupled_realizations_of_binaryPrefixMasses B
    (W := fun _ => Ω) (fun _ => μ) Y hY ?_
  intro p
  have h := tendsto_real_binaryPrefixCell_of_tendstoInMeasure hf hg hfg B p
  simp_rw [Measure.map_map (measurable_probabilityRecouplingCode B) (hf _),
    Measure.map_map (measurable_probabilityRecouplingCode B) hg] at h
  exact h

end SineBetaMom

end
