module

public import SineBetaMom.FiniteLabelRestoration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.Interval.Finset.Fin

public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The unlabelled finite angle configuration, with multiplicities retained. -/
noncomputable def angleCountingMeasure {N : ℕ} (θ : Angles N) : Measure ℝ :=
  ∑ i, Measure.dirac (θ i)

theorem angleCountingMeasure_apply {N : ℕ} (θ : Angles N) {A : Set ℝ}
    (hA : MeasurableSet A) :
    angleCountingMeasure θ A = ∑ i, A.indicator (1 : ℝ → ℝ≥0∞) (θ i) := by
  simp only [angleCountingMeasure, Measure.finsetSum_apply, Measure.dirac_apply' _ hA]

theorem measurable_angleCountingMeasure (N : ℕ) : Measurable (angleCountingMeasure (N := N)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [angleCountingMeasure_apply _ hA]
  have hOne : Measurable (1 : ℝ → ℝ≥0∞) := measurable_const
  exact Finset.measurable_sum _ fun i _ => (hOne.indicator hA).comp (measurable_pi_apply i)

theorem angleCountingMeasure_comp_perm {N : ℕ} (θ : Angles N) (σ : Equiv.Perm (Fin N)) :
    angleCountingMeasure (θ ∘ σ) = angleCountingMeasure θ := by
  simp only [angleCountingMeasure, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => Measure.dirac (θ i))

/-- Recover the indexed order statistics from a finite angle counting measure.
Rational threshold events make the construction measurable on all real measures. -/
noncomputable def anglesFromCountingMeasure (N : ℕ) (μ : Measure ℝ) (i : Fin N) : ℝ :=
  (⨅ q : ℚ, if (i.val : ℝ≥0∞) < μ (Iic (q : ℝ)) then ((q : ℝ) : EReal) else ⊤).toReal

theorem measurable_anglesFromCountingMeasure (N : ℕ) : Measurable (anglesFromCountingMeasure N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.ereal_toReal
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_lt measurable_const (Measure.measurable_coe measurableSet_Iic))
    measurable_const measurable_const

private theorem lt_angleCountingMeasure_Iic_iff {N : ℕ} {θ : Angles N}
    (hθ : Monotone θ) (i : Fin N) (x : ℝ) :
    (i.val : ℝ≥0∞) < angleCountingMeasure θ (Iic x) ↔ θ i ≤ x := by
  classical
  let E := Finset.univ.filter (fun j : Fin N => θ j ≤ x)
  have hCount : angleCountingMeasure θ (Iic x) = (E.card : ℝ≥0∞) := by
    rw [angleCountingMeasure_apply _ measurableSet_Iic]
    simp [E, Set.indicator, Finset.sum_boole]
  rw [hCount, Nat.cast_lt]
  constructor
  · intro h
    by_contra! hx
    have hSub : E ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact hx.not_ge ((hθ hji).trans (Finset.mem_filter.mp hj).2)
    have hLe := Finset.card_le_card hSub
    rw [Fin.card_Iio] at hLe
    exact h.not_ge hLe
  · intro h
    have hSub : Finset.Iic i ⊆ E := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hθ (Finset.mem_Iic.mp hj)).trans h⟩
    have hLe := Finset.card_le_card hSub
    rw [Fin.card_Iic] at hLe
    exact Nat.lt_of_succ_le hLe

private theorem anglesFromCountingMeasure_eq_of_monotone {N : ℕ} {θ : Angles N}
    (hθ : Monotone θ) : anglesFromCountingMeasure N (angleCountingMeasure θ) = θ := by
  funext i
  let a (q : ℚ) : EReal :=
    if (i.val : ℝ≥0∞) < angleCountingMeasure θ (Iic (q : ℝ)) then ((q : ℝ) : EReal) else ⊤
  change (⨅ q, a q).toReal = θ i
  have hInf : (⨅ q, a q) = (θ i : EReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt h
      have hActive := (lt_angleCountingMeasure_Iic_iff hθ i (q : ℝ)).2
        (EReal.coe_lt_coe_iff.mp hq₁).le
      have hA : a q = ((q : ℝ) : EReal) := ite_eq_left hActive
      exact hq₂.not_ge (iInf_le_of_le q hA.le)
    · apply le_iInf
      intro q
      by_cases hActive : (i.val : ℝ≥0∞) < angleCountingMeasure θ (Iic (q : ℝ))
      · rw [show a q = ((q : ℝ) : EReal) from ite_eq_left hActive]
        exact EReal.coe_le_coe ((lt_angleCountingMeasure_Iic_iff hθ i (q : ℝ)).1 hActive)
      · rw [show a q = ⊤ from ite_eq_right hActive]
        exact le_top
  rw [hInf, EReal.toReal_coe]

theorem anglesFromCountingMeasure_angles {N : ℕ} (θ : Angles N) :
    anglesFromCountingMeasure N (angleCountingMeasure θ) = sortAngles θ := by
  obtain ⟨σ, hσ⟩ := exists_sortAngles_comp_perm θ
  have hMeasure : angleCountingMeasure (sortAngles θ) = angleCountingMeasure θ := by
    rw [hσ, angleCountingMeasure_comp_perm]
  rw [← hMeasure]
  exact anglesFromCountingMeasure_eq_of_monotone (monotone_sortAngles θ)

/-- Equality of the unlabelled counting-measure laws gives the exact sorted
angle law needed to restore independent uniform labels. -/
theorem measurePreserving_anglesFromCountingMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μ : Measure (Angles N)} {X : Ω → Measure ℝ}
    (hX : MeasurePreserving X ν (μ.map (angleCountingMeasure (N := N)))) :
    MeasurePreserving (anglesFromCountingMeasure N ∘ X) ν (μ.map (sortAngles (N := N))) := by
  have hFrom := measurable_anglesFromCountingMeasure N
  have hCount := measurable_angleCountingMeasure N
  refine ⟨hFrom.comp hX.measurable, ?_⟩
  rw [← Measure.map_map hFrom hX.measurable, hX.map_eq, Measure.map_map hFrom hCount]
  exact Measure.map_congr (Filter.Eventually.of_forall anglesFromCountingMeasure_angles)

end SineBetaMom

end
