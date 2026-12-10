module

public import SineBetaMom.BrownianUniformMeshConvergence
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem tendstoInMeasure_of_absolutelyContinuous
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {μ ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    {f : ℕ → Ω → E} {g : Ω → E} (hM : ∀ n, AEMeasurable (f n) μ)
    (h : TendstoInMeasure μ f atTop g) : TendstoInMeasure ν f atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((hM n).mono_ac hν).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨rs, hrs, hR⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨rs,hrs,hR.filter_mono hν.ae_le⟩

/-- Convergence on increasing measurable sets of full union gives
convergence in the original finite measure. -/
theorem tendstoInMeasure_of_restrict_exhaustion
    {Ω E : Type*} [MeasurableSpace Ω] [EDist E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℕ → Ω → E} {L : Ω → E}
    (A : ℕ → Set Ω) (hA : ∀ m, MeasurableSet (A m)) (hMono : Monotone A)
    (hFull : ∀ᵐ ω ∂μ, ω ∈ ⋃ m, A m)
    (hLimit : ∀ m, TendstoInMeasure (μ.restrict (A m)) F atTop L) :
    TendstoInMeasure μ F atTop L := by
  have hEmpty : μ (⋂ m, (A m)ᶜ) = 0 := by
    have hUnion : μ (⋃ m, A m)ᶜ = 0 := ae_iff.mp hFull
    rw [compl_iUnion] at hUnion
    exact hUnion
  have hTail := tendsto_measure_iInter_atTop (μ := μ) (s := fun m => (A m)ᶜ)
    (fun m => (hA m).compl.nullMeasurableSet)
    (fun m n hmn => compl_subset_compl.mpr (hMono hmn))
    ⟨0,measure_ne_top μ _⟩
  rw [hEmpty] at hTail
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  let η' := η/2
  have hη' : 0 < η' := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨m,hm⟩ := ENNReal.tendsto_atTop_zero.mp hTail η' hη'
  have hm' : μ (A m)ᶜ ≤ η' := hm m le_rfl
  obtain ⟨N,hN⟩ := ENNReal.tendsto_atTop_zero.mp (hLimit m ε hε) η' hη'
  refine ⟨N,fun n hn => ?_⟩
  let E := {ω | ε ≤ edist (F n ω) (L ω)}
  have hSplit : E = (E ∩ A m) ∪ (E ∩ (A m)ᶜ) :=
    (inter_union_compl E (A m)).symm
  calc
    μ E ≤ μ (E ∩ A m) + μ (E ∩ (A m)ᶜ) := by
      conv_lhs => rw [hSplit]
      exact measure_union_le _ _
    _ ≤ (μ.restrict (A m)) E + μ (A m)ᶜ := by
      rw [Measure.restrict_apply' (hA m)]
      exact add_le_add le_rfl (measure_mono inter_subset_right)
    _ ≤ η'+η' := add_le_add (hN n hn) hm'
    _ = η := ENNReal.add_halves _

end SineBetaMom

end
