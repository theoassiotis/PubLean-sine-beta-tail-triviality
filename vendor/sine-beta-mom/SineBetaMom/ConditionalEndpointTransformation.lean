module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.HasLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- A transformation depending on the observed endpoint is independent
of that endpoint when its transformed conditional law is constant almost
everywhere under the endpoint marginal. -/
theorem hasLaw_pair_transform_of_condDistrib_constant
    {Ω A B D : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] [MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure D} [IsProbabilityMeasure ν]
    {q : Ω → A} {x : Ω → B} (hq : Measurable q) (hx : Measurable x)
    {T : A × B → D} (hT : Measurable T)
    (hCond : ∀ᵐ a ∂μ.map q, (condDistrib x q μ a).map (fun b => T (a,b)) = ν) :
    HasLaw (fun ω => (q ω, T (q ω, x ω))) ((μ.map q).prod ν) μ := by
  let I (w : A × B) := (w.1,T w)
  have hI : Measurable I := measurable_fst.prodMk hT
  have hqx : Measurable (fun ω => (q ω,x ω)) := hq.prodMk hx
  let : IsProbabilityMeasure (μ.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  let κ := condDistrib x q μ
  refine ⟨(hI.comp hqx).aemeasurable, ?_⟩
  change μ.map (I ∘ fun ω => (q ω,x ω)) = (μ.map q).prod ν
  rw [← Measure.map_map hI hqx, ← compProd_map_condDistrib hq.aemeasurable hx.aemeasurable]
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hI (hU.prod hV), Measure.compProd_apply (hI (hU.prod hV)), Measure.prod_prod]
  have hSec : (fun a => κ a (Prod.mk a ⁻¹' (I ⁻¹' (U ×ˢ V)))) =ᵐ[μ.map q]
      U.indicator (fun _ => ν V) := by
    classical
    filter_upwards [hCond] with a ha
    by_cases h : a ∈ U
    · have ht : Measurable (fun b : B => T (a,b)) := hT.comp (measurable_const.prodMk measurable_id)
      have hEq : Prod.mk a ⁻¹' (I ⁻¹' (U ×ˢ V)) = (fun b : B => T (a,b)) ⁻¹' V := by
        ext b
        simp [I,h]
      rw [hEq, ← Measure.map_apply ht hV, ha, indicator_of_mem h]
    · have hEq : Prod.mk a ⁻¹' (I ⁻¹' (U ×ˢ V)) = ∅ := by
        ext b
        simp [I,h]
      rw [hEq, measure_empty, indicator_of_notMem h]
  rw [lintegral_congr_ae hSec, lintegral_indicator hU, lintegral_const, Measure.restrict_apply_univ, mul_comm]

end SineBetaMom

end
