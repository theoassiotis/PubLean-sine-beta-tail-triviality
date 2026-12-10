module

public import SineBetaDLR.MainStatement
public import SineBetaDLR.BinomialLaw
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

                                                                           
def circularAngleWindow : Window where
  carrier := Ico (-Real.pi) Real.pi
  measurable := measurableSet_Ico
  bounded := Metric.isBounded_Ico _ _
  volume_pos := by
    rw [Real.volume_Ico, ENNReal.ofReal_pos]
    linarith [Real.pi_pos]

theorem circular_exp_injOn :
    InjOn (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) (Ico (-Real.pi) Real.pi) := by
  intro x hx y hy hxy
  apply Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith) hx hy
  apply Subtype.ext
  simpa only [Circle.coe_exp, mul_comm Complex.I] using hxy

theorem circular_chord_norm_le_two (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ 2 := by
  calc
    _ ≤ ‖Complex.exp (Complex.I * (x : ℂ))‖ + ‖Complex.exp (Complex.I * (y : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by norm_num [Complex.norm_exp_I_mul_ofReal]

theorem measurable_labelledCircularWeight {N : ℕ} (β : ℝ) :
    Measurable (@labelledCircularWeight N β) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro i _
  apply Finset.measurable_fun_prod
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    fun_prop
  · simp only [ite_eq_right hij]
    exact measurable_const

theorem labelledCircularWeight_le {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (θ : Fin N → ℝ) :
    labelledCircularWeight β θ ≤
      ENNReal.ofReal (((max 1 ((2 : ℝ) ^ β)) ^ N) ^ N) := by
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∏ _i : Fin N, ∏ _j : Fin N, max 1 ((2 : ℝ) ^ β) := by
      apply Finset.prod_le_prod₀
      · intro i _
        apply Finset.prod_nonneg
        intro j _
        split_ifs <;> positivity
      · intro i _
        apply Finset.prod_le_prod₀
        · intro j _
          split_ifs <;> positivity
        · intro j _
          split_ifs with hij
          · exact (Real.rpow_le_rpow (norm_nonneg _) (circular_chord_norm_le_two _ _) hβ).trans
              (le_max_right _ _)
          · exact le_max_left _ _
    _ = _ := by simp

theorem labelledCircularWeight_pos_of_injective {N : ℕ} (β : ℝ) (θ : Fin N → ℝ)
    (hmem : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (hinj : Function.Injective θ) :
    0 < labelledCircularWeight β θ := by
  apply ENNReal.ofReal_pos.mpr
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · apply Real.rpow_pos_of_pos
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro heq
    exact (ne_of_lt hij) (hinj (circular_exp_injOn (hmem i) (hmem j) heq))
  · exact zero_lt_one

theorem ae_labelledCircularWeight_pos (β : ℝ) (N : ℕ) :
    ∀ᵐ θ ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)),
      0 < labelledCircularWeight β θ := by
  have hmem := ae_independentCoordinates_mem circularAngleWindow N
  have hinj := ae_independentCoordinates_injective N (uniformOn circularAngleWindow.carrier)
  exact (hmem.and hinj).mono (fun θ hθ => labelledCircularWeight_pos_of_injective β θ hθ.1 hθ.2)

theorem circularPartition_pos (β : ℝ) (N : ℕ) :
    0 < ∫⁻ θ, labelledCircularWeight β θ
      ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)) := by
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) := uniformOn_probability circularAngleWindow
  apply pos_iff_ne_zero.mpr
  intro hz
  have hae := (lintegral_eq_zero_iff (measurable_labelledCircularWeight β)).mp hz
  obtain ⟨θ, hθpos, hθzero⟩ := ((ae_labelledCircularWeight_pos β N).and hae).exists
  exact hθpos.ne' hθzero

theorem circularPartition_lt_top {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    (∫⁻ θ, labelledCircularWeight β θ
      ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))) < ⊤ := by
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) := uniformOn_probability circularAngleWindow
  apply lt_of_le_of_lt (lintegral_mono (labelledCircularWeight_le hβ))
  simp

theorem labelledCircularLaw_absolutelyContinuous (β : ℝ) (N : ℕ) :
    labelledCircularLaw β N ≪ independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)) :=
  (withDensity_absolutelyContinuous _ _).smul_left _

/-- The exact labelled circular law has a finite, positive normalization and is
a probability, including the zero-particle sector. -/
theorem labelledCircularLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (labelledCircularLaw β N) := by
  constructor
  rw [labelledCircularLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (circularPartition_pos β N).ne'
    (circularPartition_lt_top hβ.le N).ne

theorem ae_labelledCircularLaw_mem (β : ℝ) (N : ℕ) :
    ∀ᵐ θ ∂labelledCircularLaw β N, ∀ i, θ i ∈ Ico (-Real.pi) Real.pi :=
  (labelledCircularLaw_absolutelyContinuous β N).ae_le
    (ae_independentCoordinates_mem circularAngleWindow N)

theorem ae_labelledCircularLaw_injective (β : ℝ) (N : ℕ) :
    ∀ᵐ θ ∂labelledCircularLaw β N, Function.Injective θ :=
  (labelledCircularLaw_absolutelyContinuous β N).ae_le
    (ae_independentCoordinates_injective N (uniformOn circularAngleWindow.carrier))

theorem measurable_circularConfigurationTuple (N : ℕ) :
    Measurable (fun θ : Fin N → ℝ =>
      Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * θ i)) := by
  apply (Configuration.measurable_ofTuple N).comp
  exact measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply i : Measurable (fun θ : Fin N → ℝ => θ i)).const_mul
      ((N : ℝ) / (2 * Real.pi)))

theorem circularConfigurationLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (circularConfigurationLaw β N) := by
  have := labelledCircularLaw_probability hβ N
  unfold circularConfigurationLaw
  infer_instance

private theorem circular_scaled_tuple_injective {N : ℕ} {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) :
    Function.Injective (fun i => (N : ℝ) / (2 * Real.pi) * θ i) := by
  by_cases hN : N = 0
  · subst N
    exact Function.injective_of_subsingleton _
  · have hs : (N : ℝ) / (2 * Real.pi) ≠ 0 := by
      apply div_ne_zero (Nat.cast_ne_zero.mpr hN)
      positivity
    intro i j hij
    exact hθ (mul_left_cancel₀ hs hij)

/-- The circular configuration law is almost surely simple for every sector,
including `N = 0`. -/
theorem ae_circularConfigurationLaw_simple (β : ℝ) (N : ℕ) :
    ∀ᵐ γ ∂circularConfigurationLaw β N, γ.Simple := by
  apply (ae_map_iff (measurable_circularConfigurationTuple N).aemeasurable
    Configuration.measurableSet_simple).mpr
  exact (ae_labelledCircularLaw_injective β N).mono (fun θ hθ =>
    ofTuple_simple_of_injective _ (circular_scaled_tuple_injective hθ))

@[simp] theorem circularConfigurationLaw_nonsimple (β : ℝ) (N : ℕ) :
    circularConfigurationLaw β N {γ | ¬γ.Simple} = 0 :=
  ae_circularConfigurationLaw_simple β N

/-- The unfolded circular particles lie in the centered cell of length `N`. -/
def circularCell (N : ℕ) : Set ℝ := Ico (-(N : ℝ) / 2) ((N : ℝ) / 2)

theorem circular_scaled_tuple_mem_cell {N : ℕ} (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) :
    ∀ i, (N : ℝ) / (2 * Real.pi) * θ i ∈ circularCell N := by
  by_cases hN : N = 0
  · subst N
    intro i
    exact Fin.elim0 i
  · have ha : 0 < (N : ℝ) / (2 * Real.pi) := by
      apply div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
      positivity
    have hscale : ((N : ℝ) / (2 * Real.pi)) * (2 * Real.pi) = N :=
      div_mul_cancel₀ _ (by positivity)
    intro i
    change -(N : ℝ) / 2 ≤ _ ∧ _ < (N : ℝ) / 2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (hθ i).1 ha.le]
    · nlinarith [mul_lt_mul_of_pos_left (hθ i).2 ha]

theorem ae_circularConfigurationLaw_mem_fibre (β : ℝ) (N : ℕ) :
    ∀ᵐ γ ∂circularConfigurationLaw β N, γ ∈ Configuration.fibre (circularCell N) N := by
  apply (ae_map_iff (measurable_circularConfigurationTuple N).aemeasurable
    (Configuration.measurableSet_fibre measurableSet_Ico N)).mpr
  exact (ae_labelledCircularLaw_mem β N).mono (fun θ hθ =>
    ofTuple_mem_fibre _ (circular_scaled_tuple_mem_cell θ hθ))

@[simp] theorem circularConfigurationLaw_compl_fibre (β : ℝ) (N : ℕ) :
    circularConfigurationLaw β N (Configuration.fibre (circularCell N) N)ᶜ = 0 :=
  ae_circularConfigurationLaw_mem_fibre β N

theorem circularConfigurationLaw_fibre {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    circularConfigurationLaw β N (Configuration.fibre (circularCell N) N) = 1 := by
  have := circularConfigurationLaw_probability hβ N
  rw [← measure_univ (μ := circularConfigurationLaw β N),
    ← measure_add_measure_compl (Configuration.measurableSet_fibre
      (s := circularCell N) measurableSet_Ico N),
    circularConfigurationLaw_compl_fibre, add_zero]

end
end SineBetaDLR

end
