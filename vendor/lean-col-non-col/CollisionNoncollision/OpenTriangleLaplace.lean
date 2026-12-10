module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Positive-time Tonelli and translation for the occupation renewal triangle. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal

/-- Translation of a nonnegative integral over the positive half-line. -/
theorem lintegral_Ici_add_eq (f : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ u in Ici (0 : ℝ), f (s + u)) = ∫⁻ t in Ici s, f t := by
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  calc
    _ = ∫⁻ u, (Ici s).indicator f (s + u) := by
      apply lintegral_congr
      intro u
      by_cases hu : 0 ≤ u
      · rw [indicator_of_mem hu, indicator_of_mem (show s + u ∈ Ici s by change s ≤ s + u; linarith)]
      · rw [indicator_of_notMem hu, indicator_of_notMem (show s + u ∉ Ici s by change ¬ s ≤ s + u; linarith)]
    _ = _ := lintegral_add_left_eq_self _ s

/-- Tonelli on `0 ≤ s ≤ t`, followed by the exact gap substitution `t=s+u`. -/
theorem lintegral_triangle_eq_lintegral_shift {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) t, F (s, t)) =
      ∫⁻ s in Ici (0 : ℝ), ∫⁻ u in Ici (0 : ℝ), F (s, s + u) := by
  let H (p : ℝ × ℝ) := (Icc (0 : ℝ) p.1).indicator (fun s => F (s, p.1)) p.2
  have hH : Measurable H := by
    change Measurable ({p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}.indicator
      (fun p => F (p.2, p.1)))
    exact (hF.comp measurable_swap).indicator
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hInner (s : ℝ) : (∫⁻ t in Ici (0 : ℝ), H (t, s)) =
      (Ici (0 : ℝ)).indicator (fun s => ∫⁻ t in Ici s, F (s, t)) s := by
    by_cases hs : 0 ≤ s
    · rw [indicator_of_mem hs]
      calc
        _ = ∫⁻ t in Ici (0 : ℝ), (Ici s).indicator (fun t => F (s, t)) t := by
          apply lintegral_congr
          intro t
          by_cases hst : s ≤ t
          · change (Icc (0 : ℝ) t).indicator (fun s => F (s, t)) s = _
            rw [indicator_of_mem (show s ∈ Icc (0 : ℝ) t from ⟨hs, hst⟩),
              indicator_of_mem (show t ∈ Ici s from hst)]
          · dsimp only [H]
            rw [indicator_of_notMem (show s ∉ Icc (0 : ℝ) t from fun h => hst h.2),
              indicator_of_notMem (show t ∉ Ici s from hst)]
        _ = _ := by
          rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
            inter_eq_left.mpr (show Ici s ⊆ Ici (0 : ℝ) from fun t ht => hs.trans ht)]
    · rw [indicator_of_notMem hs]
      apply lintegral_eq_zero_of_ae_eq_zero
      exact Eventually.of_forall fun t => indicator_of_notMem (show s ∉ Icc (0 : ℝ) t from fun h => hs h.1) _
  calc
    _ = ∫⁻ t in Ici (0 : ℝ), ∫⁻ s, H (t, s) := by
      apply lintegral_congr
      intro t
      exact (lintegral_indicator measurableSet_Icc (fun s => F (s, t))).symm
    _ = ∫⁻ s, ∫⁻ t in Ici (0 : ℝ), H (t, s) :=
      lintegral_lintegral_swap hH.aemeasurable
    _ = ∫⁻ s in Ici (0 : ℝ), ∫⁻ t in Ici s, F (s, t) := by
      simp_rw [hInner]
      exact lintegral_indicator measurableSet_Ici _
    _ = _ := by
      apply lintegral_congr
      intro s
      exact (lintegral_Ici_add_eq (fun t => F (s, t)) s).symm

end CollisionNoncollision
