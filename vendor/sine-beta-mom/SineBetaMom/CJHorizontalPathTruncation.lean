module

public import SineBetaMom.CJHorizontalPathFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Symmetric truncation is used only for the fixed finite strip of unsafe
Pearson coordinates. It preserves centering even for the Cauchy endpoint. -/
noncomputable def cjHorizontalTruncate (T x : ℝ) : ℝ := if |x| ≤ T then x else 0

theorem measurable_cjHorizontalTruncate (T : ℝ) : Measurable (cjHorizontalTruncate T) := by
  have hAbs : Measurable (fun x : ℝ => |x|) := by
    simpa only [Real.norm_eq_abs, id_eq] using (measurable_id : Measurable (fun x : ℝ => x)).norm
  exact Measurable.ite (measurableSet_le hAbs measurable_const) measurable_id measurable_const

theorem abs_cjHorizontalTruncate_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |cjHorizontalTruncate T x| ≤ T := by
  unfold cjHorizontalTruncate
  split
  · assumption
  · simpa using hT

@[simp] theorem cjHorizontalTruncate_neg (T x : ℝ) :
    cjHorizontalTruncate T (-x) = -cjHorizontalTruncate T x := by
  by_cases h : |x| ≤ T <;> simp [cjHorizontalTruncate, abs_neg, h]

theorem memLp_cjHorizontalTruncate {m T : ℝ} (hm : 1 ≤ m) (hT : 0 ≤ T) :
    MemLp (cjHorizontalTruncate T) 2 (cjPearsonLaw m) := by
  let _ := cjPearsonLaw_isProbabilityMeasure hm
  apply MemLp.of_bound (measurable_cjHorizontalTruncate T).aestronglyMeasurable T
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_cjHorizontalTruncate_le hT x

/-- Truncating symmetrically has mean zero without assuming the untruncated
coordinate has a first moment. -/
theorem integral_cjHorizontalTruncate (m T : ℝ) :
    (∫ x, cjHorizontalTruncate T x ∂cjPearsonLaw m) = 0 := by
  rw [cjPearsonLaw, integral_withDensity_eq_integral_toReal_smul (by
    unfold cjPearsonDensity
    fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let G (x : ℝ) := (ENNReal.ofReal (cjPearsonDensity m x)).toReal • cjHorizontalTruncate T x
  have hG : Measurable G := by
    have hD : Measurable (fun x : ℝ => (ENNReal.ofReal (cjPearsonDensity m x)).toReal) := by
      unfold cjPearsonDensity
      fun_prop
    convert hD.smul (measurable_cjHorizontalTruncate T) using 1
  have h := integral_map (μ := (volume : Measure ℝ)) measurable_neg.aemeasurable hG.aestronglyMeasurable
  rw [Measure.map_neg_eq_self] at h
  have hOdd (x : ℝ) : G (-x) = -G x := by simp [G, cjPearsonDensity]
  change (∫ x, G x) = 0
  simp_rw [hOdd] at h
  rw [integral_neg] at h
  linarith

noncomputable def cjHorizontalTruncatedPearsonLaw (m T : ℝ) : Measure ℝ :=
  (cjPearsonLaw m).map (cjHorizontalTruncate T)

theorem measurePreserving_cjHorizontalTruncate (m T : ℝ) :
    MeasurePreserving (cjHorizontalTruncate T) (cjPearsonLaw m) (cjHorizontalTruncatedPearsonLaw m T) :=
  ⟨measurable_cjHorizontalTruncate T, rfl⟩

theorem cjHorizontalTruncatedPearsonLaw_isProbabilityMeasure {m : ℝ} (hm : 1 ≤ m) (T : ℝ) :
    IsProbabilityMeasure (cjHorizontalTruncatedPearsonLaw m T) := by
  let _ := cjPearsonLaw_isProbabilityMeasure hm
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_cjHorizontalTruncate T).aemeasurable).mpr inferInstance

theorem cjHorizontalTruncatedPearson_mean_zero (m T : ℝ) :
    (∫ x, x ∂cjHorizontalTruncatedPearsonLaw m T) = 0 := by
  have h := integral_map (μ := cjPearsonLaw m) (f := fun x : ℝ => x)
    (measurable_cjHorizontalTruncate T).aemeasurable
    (measurable_id : Measurable (fun x : ℝ => x)).aestronglyMeasurable
  exact h.trans (integral_cjHorizontalTruncate m T)

theorem memLp_id_cjHorizontalTruncatedPearson {m T : ℝ} (hm : 1 ≤ m) (hT : 0 ≤ T) :
    MemLp (fun x : ℝ => x) 2 (cjHorizontalTruncatedPearsonLaw m T) := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  have hSq := (memLp_cjHorizontalTruncate hm hT).integrable_sq
  exact ((measurePreserving_cjHorizontalTruncate m T).integrable_comp
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ (2 : ℕ))
      (cjHorizontalTruncatedPearsonLaw m T))).mp hSq

theorem integral_cjHorizontalTruncatedPearson_sq_le {m T : ℝ} (hm : 1 ≤ m) (hT : 0 ≤ T) :
    (∫ x, x ^ (2 : ℕ) ∂cjHorizontalTruncatedPearsonLaw m T) ≤ T ^ (2 : ℕ) := by
  let _ := cjPearsonLaw_isProbabilityMeasure hm
  rw [cjHorizontalTruncatedPearsonLaw, integral_map
    (measurable_cjHorizontalTruncate T).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ (2 : ℕ))
      ((cjPearsonLaw m).map (cjHorizontalTruncate T)))]
  calc
    _ ≤ ∫ _ : ℝ, T ^ (2 : ℕ) ∂cjPearsonLaw m := by
      apply integral_mono (memLp_cjHorizontalTruncate hm hT).integrable_sq (integrable_const _)
      intro x
      have hSq := (sq_le_sq₀ (abs_nonneg (cjHorizontalTruncate T x)) hT).mpr
        (abs_cjHorizontalTruncate_le hT x)
      simpa only [sq_abs] using hSq
    _ = _ := by simp

end SineBetaMom

end
