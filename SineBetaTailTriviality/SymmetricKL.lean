module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal

namespace SineBetaTailTriviality

variable {α : Type*} [MeasurableSpace α]

/-- The negative part of a log likelihood is integrable against its first finite measure.
The reverse Radon--Nikodym derivative dominates it. -/
theorem integrable_negPart_llr {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) : Integrable (fun x => max 0 (-llr ν μ x)) ν := by
  have he : Integrable (fun x => Real.exp (-llr ν μ x)) ν :=
    Measure.integrable_toReal_rnDeriv.congr (exp_neg_llr hνμ).symm
  refine he.mono' (by fun_prop) (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  apply max_le
  · positivity
  · linarith [Real.add_one_le_exp (-llr ν μ x)]

/-- Integrability of a sum and of both negative parts implies integrability of each summand. -/
theorem integrable_pair_of_integrable_sum_negParts {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hsum : Integrable (fun x => f x + g x) μ)
    (hnf : Integrable (fun x => max 0 (-f x)) μ)
    (hng : Integrable (fun x => max 0 (-g x)) μ) : Integrable f μ ∧ Integrable g μ := by
  have hi : Integrable (fun x => |f x + g x| + max 0 (-f x) + max 0 (-g x)) μ :=
    (hsum.abs.add hnf).add hng
  have hbound (a b : ℝ) : |a| ≤ |a + b| + max 0 (-a) + max 0 (-b) := by
    apply abs_le.mpr
    constructor
    · linarith [le_max_left 0 (-a), le_max_right 0 (-a), le_max_left 0 (-b), abs_nonneg (a + b)]
    · linarith [le_abs_self (a + b), le_max_left 0 (-a), le_max_right 0 (-b)]
  constructor
  · exact hi.mono' hf (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound (f x) (g x)))
  · exact hi.mono' hg (Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, add_comm (g x) (f x), add_right_comm _ (max 0 (-g x))]
        using hbound (g x) (f x)))

/-- The two transported log likelihoods are separately integrable when their sum is. -/
theorem integrable_transported_llr_pair {μ : Measure α} [IsProbabilityMeasure μ]
    {TPlus TMinus : α → α} (hTPlus : Measurable TPlus) (hTMinus : Measurable TMinus)
    (hPlus : μ.map TPlus ≪ μ) (hMinus : μ.map TMinus ≪ μ)
    (hint : Integrable (fun x => llr (μ.map TPlus) μ (TPlus x) +
      llr (μ.map TMinus) μ (TMinus x)) μ) :
    Integrable (llr (μ.map TPlus) μ) (μ.map TPlus) ∧
      Integrable (llr (μ.map TMinus) μ) (μ.map TMinus) := by
  have hnPlus := integrable_negPart_llr hPlus
  have hnMinus := integrable_negPart_llr hMinus
  have hnPlus' : Integrable (fun x => max 0 (-llr (μ.map TPlus) μ (TPlus x))) μ :=
    (integrable_map_measure (by fun_prop) hTPlus.aemeasurable).mp hnPlus
  have hnMinus' : Integrable (fun x => max 0 (-llr (μ.map TMinus) μ (TMinus x))) μ :=
    (integrable_map_measure (by fun_prop) hTMinus.aemeasurable).mp hnMinus
  have hp := integrable_pair_of_integrable_sum_negParts
    ((stronglyMeasurable_llr _ _).comp_measurable hTPlus).aestronglyMeasurable
    ((stronglyMeasurable_llr _ _).comp_measurable hTMinus).aestronglyMeasurable hint hnPlus' hnMinus'
  exact ⟨(integrable_map_measure (by fun_prop) hTPlus.aemeasurable).mpr hp.1,
    (integrable_map_measure (by fun_prop) hTMinus.aemeasurable).mpr hp.2⟩

/-- The integration step in v1 Lemma 2.1: a nonnegative integrable symmetric log likelihood
integrates to the sum of the two relative entropies. -/
theorem symmetric_klDiv_eq_lintegral {μ : Measure α} [IsProbabilityMeasure μ]
    {TPlus TMinus : α → α} (hTPlus : Measurable TPlus) (hTMinus : Measurable TMinus)
    (hPlus : μ.map TPlus ≪ μ) (hMinus : μ.map TMinus ≪ μ)
    (hint : Integrable (fun x => llr (μ.map TPlus) μ (TPlus x) +
      llr (μ.map TMinus) μ (TMinus x)) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ llr (μ.map TPlus) μ (TPlus x) +
      llr (μ.map TMinus) μ (TMinus x)) :
    klDiv (μ.map TPlus) μ + klDiv (μ.map TMinus) μ =
      ∫⁻ x, ENNReal.ofReal (llr (μ.map TPlus) μ (TPlus x) +
        llr (μ.map TMinus) μ (TMinus x)) ∂μ := by
  obtain ⟨hiPlus, hiMinus⟩ := integrable_transported_llr_pair hTPlus hTMinus hPlus hMinus hint
  have hmPlus : (μ.map TPlus).real univ = μ.real univ := by
    simp [measureReal_def, Measure.map_apply hTPlus MeasurableSet.univ]
  have hmMinus : (μ.map TMinus).real univ = μ.real univ := by
    simp [measureReal_def, Measure.map_apply hTMinus MeasurableSet.univ]
  have hpPlus := integral_llr_add_sub_measure_univ_nonneg hPlus hiPlus
  have hpMinus := integral_llr_add_sub_measure_univ_nonneg hMinus hiMinus
  rw [hmPlus, add_sub_cancel_right] at hpPlus
  rw [hmMinus, add_sub_cancel_right] at hpMinus
  rw [klDiv_of_ac_of_integrable hPlus hiPlus, klDiv_of_ac_of_integrable hMinus hiMinus,
    hmPlus, hmMinus, add_sub_cancel_right, add_sub_cancel_right,
    ← ENNReal.ofReal_add hpPlus hpMinus,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  have hcPlus : Integrable (fun x => llr (μ.map TPlus) μ (TPlus x)) μ := by
    exact (integrable_map_measure (by fun_prop) hTPlus.aemeasurable).mp hiPlus
  have hcMinus : Integrable (fun x => llr (μ.map TMinus) μ (TMinus x)) μ := by
    exact (integrable_map_measure (by fun_prop) hTMinus.aemeasurable).mp hiMinus
  rw [integral_add hcPlus hcMinus,
    integral_map hTPlus.aemeasurable (by fun_prop), integral_map hTMinus.aemeasurable (by fun_prop)]

end SineBetaTailTriviality
end
