module

public import SineBetaMom.CountableObservationCouplingKernel
public import SineBetaMom.CouplingTransfer
import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace SineBetaMom

/-- Glue a family of row couplings over their common base marginal.
The auxiliary coordinates retain each entire prescribed joint row law. -/
theorem exists_jointObservationCoupling {A ι : Type*} {W : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (W i)]
    [∀ i, StandardBorelSpace (W i)] [∀ i, Nonempty (W i)]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : (i : ι) → Measure (A × W i))
    [∀ i, IsProbabilityMeasure (ρ i)] (hBase : ∀ i, (ρ i).map Prod.fst = μ) :
    ∃ ν : Measure (A × ((i : ι) → W i)), IsProbabilityMeasure ν ∧
      MeasurePreserving Prod.fst ν μ ∧
      ∀ i, MeasurePreserving (fun p => (p.1, p.2 i)) ν (ρ i) := by
  let κ (i : ι) : Kernel A (W i) :=
    condDistrib (Prod.snd : A × W i → W i) Prod.fst (ρ i)
  let K := productObservationKernel κ
  let ν := μ ⊗ₘ K
  refine ⟨ν, inferInstance, ⟨measurable_fst, Measure.fst_compProd μ K⟩, fun i => ?_⟩
  refine ⟨measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd), ?_⟩
  have hDis := compProd_map_condDistrib (μ := ρ i)
    (measurable_fst : Measurable (Prod.fst : A × W i → A)).aemeasurable
    (measurable_snd : Measurable (Prod.snd : A × W i → W i)).aemeasurable
  have hPair : (fun p : A × W i => (p.1,p.2)) = id := funext fun p => by cases p; rfl
  rw [hBase i, hPair, Measure.map_id] at hDis
  change (μ ⊗ₘ K).map (Prod.map id (fun z => z i)) = ρ i
  rw [← Measure.compProd_map (measurable_pi_apply i), map_eval_productObservationKernel]
  exact hDis

/-- Couple countably many standard-Borel rows to the same base, assigning
each its prescribed law and matching all row observations almost surely. -/
theorem exists_countableObservationCoupling {A ι : Type*} {B W : ι → Type*} [Countable ι]
    [MeasurableSpace A] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableEq (B i)]
    [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)] [∀ i, Nonempty (W i)]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : (i : ι) → Measure (W i))
    [∀ i, IsProbabilityMeasure (ν i)]
    {Z : (i : ι) → A → B i} {X : (i : ι) → W i → B i}
    (hZ : ∀ i, Measurable (Z i)) (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, μ.map (Z i) = (ν i).map (X i)) :
    ∃ ρ : Measure (A × ((i : ι) → W i)), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ μ ∧
      (∀ i, MeasurePreserving (fun p => p.2 i) ρ (ν i)) ∧
      ∀ᵐ p ∂ρ, ∀ i, Z i p.1 = X i (p.2 i) := by
  classical
  choose ρ hBase hRow hEq using fun i =>
    exists_observationCoupling μ (ν i) (hZ i) (hX i) (hLaw i)
  let : ∀ i, IsProbabilityMeasure (ρ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hBase i).measurable.aemeasurable).mp (by
      rw [(hBase i).map_eq]
      infer_instance)
  obtain ⟨η,hProb,hηBase,hηRow⟩ := exists_jointObservationCoupling μ ρ (fun i => (hBase i).map_eq)
  exact ⟨η,hProb,hηBase,fun i => (hRow i).comp (hηRow i),
    ae_all_iff.mpr fun i => (hηRow i).quasiMeasurePreserving.ae (hEq i)⟩

end SineBetaMom

end
