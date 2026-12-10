module

public import SineBetaTailTriviality.DeformationCost
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

@[simp] theorem pairCost_diag (R a x : ℝ) : pairCost R a (x,x) = 0 := by
  simp [pairCost, cutoffQuotient, symmetricLogCost]

theorem pairCost_symm (R a x y : ℝ) : pairCost R a (x,y) = pairCost R a (y,x) := by
  have h : cutoffQuotient R x y = cutoffQuotient R y x := by
    unfold cutoffQuotient
    rw [← neg_sub, ← neg_sub y x, neg_div_neg_eq]
  simp only [pairCost, h]

theorem pairCost_eq_zero_of_outside {R x y : ℝ} (hR : 0 < R)
    (hx : 2 * R ≤ |x|) (hy : 2 * R ≤ |y|) (a : ℝ) : pairCost R a (x,y) = 0 := by
  simp [pairCost, cutoffQuotient, symmetricLogCost, cutoff_eq_zero hR hx, cutoff_eq_zero hR hy]

theorem jacobianCost_eq_zero_of_outside {R x : ℝ} (hR : 0 < R)
    (hx : 2 * R ≤ |x|) (a : ℝ) : jacobianCost R a x = 0 := by
  have hl : x ∉ Ioo (-2 * R) (-R) := by
    rintro ⟨h₁, h₂⟩
    rw [abs_of_neg (by linarith only [h₂, hR])] at hx
    linarith
  have hr : x ∉ Ioo R (2 * R) := by
    rintro ⟨h₁, h₂⟩
    rw [abs_of_pos (by linarith only [h₁, hR])] at hx
    linarith
  unfold jacobianCost cutoffDerivative
  simp only [hl, hr, ite_false, symmetricLogCost, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero, Real.log_one, neg_zero, ENNReal.ofReal_zero]

/-- The nonnegative configuration cost in equation (13), with the diagonal
included at its zero value. -/
noncomputable def configurationSymmetricCost (β R a : ℝ) (γ : Configuration) : ℝ≥0∞ :=
  (∫⁻ x, jacobianCost R a x ∂γ.measure) +
    ENNReal.ofReal (β / 2) * ∫⁻ z, pairCost R a z ∂(γ.measure.prod γ.measure)

theorem measurable_configurationSymmetricCost (β R a : ℝ) :
    Measurable (configurationSymmetricCost β R a) :=
  measurable_configurationCostWith β (measurable_jacobianCost R a) (measurable_pairCost R a)

/-- The diagonal-free pair contribution counts each interior pair twice and
each interior–exterior pair in both orientations, as in equation (13). -/
theorem configurationSymmetricCost_add_ofTuple {β R a : ℝ} (hβ : 0 ≤ β) (hR : 0 < R)
    (η : Configuration) (hη : ∀ᵐ u ∂η.measure, 2 * R ≤ |u|) {n : ℕ}
    (x : Fin n → ℝ) :
    configurationSymmetricCost β R a (η.add (Configuration.ofTuple x)) =
      (∑ i, jacobianCost R a (x i)) +
        ENNReal.ofReal β * ((∑ i, ∑ j, if i < j then pairCost R a (x i,x j) else 0) +
          ∑ i, ∫⁻ u, pairCost R a (x i,u) ∂η.measure) := by
  apply configurationCostWith_add_ofTuple hβ (measurable_pairCost R a)
    (pairCost_diag R a) (pairCost_symm R a)
  · exact hη.mono fun _ hu => jacobianCost_eq_zero_of_outside hR hu a
  · exact hη.mono fun _ hu => hη.mono fun _ hv => pairCost_eq_zero_of_outside hR hu hv a

theorem lintegral_pairCost_restrict_offDiagonal (R a : ℝ) (ν : Measure (ℝ × ℝ)) :
    (∫⁻ z, pairCost R a z ∂ν.restrict {z : ℝ × ℝ | z.1 ≠ z.2}) =
      ∫⁻ z, pairCost R a z ∂ν :=
  lintegral_restrict_offDiagonal_of_diag_zero (pairCost_diag R a) ν

/-- The Campbell and Tonelli step taking equation (13) to equation (5). -/
theorem lintegral_configurationSymmetricCost (β R a : ℝ) (P : PointProcess) :
    (∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration)) =
      (∫⁻ x, jacobianCost R a x ∂intensityMeasure P) +
        ENNReal.ofReal (β / 2) * ∫⁻ z, pairCost R a z ∂meanSimpleOrderedPairs P :=
  lintegral_configurationCostWith β P (measurable_jacobianCost R a)
    (measurable_pairCost R a) (pairCost_diag R a)

/-- The finite coefficient that multiplies the two squared seminorms in (6). -/
noncomputable def cutoffEntropyFactor (R a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ 2 / (1 - (|a| / R) ^ 2))

/-- Equation (6) for the cutoff in Lemma 2.2, for every admissible scale. -/
theorem lintegral_configurationSymmetricCost_le {P : PointProcess} (hI : UnitIntensity P)
    {M : ℝ≥0∞} (hPair : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)))
    {β R a : ℝ} (ha : |a| < R) :
    (∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration)) ≤
      cutoffEntropyFactor R a * (ENNReal.ofReal (2 / R) +
        ENNReal.ofReal (β / 2) * (M * halfSobolevEnergy unitCutoff)) := by
  have hR : 0 < R := (abs_nonneg a).trans_lt ha
  have hSmall : |a| * (1 / R) < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hR).2 ha
  have hBound {d : ℝ} (hd : |d| ≤ 1 / R) :
      ENNReal.ofReal (symmetricLogCost (a * d)) ≤
        cutoffEntropyFactor R a * ENNReal.ofReal (d ^ 2) := by
    simpa only [cutoffEntropyFactor, mul_one_div] using ofReal_symmetricLogCost_mul_le hSmall hd
  have h := lintegral_configurationCostWith_le hI hPair β
    (measurable_jacobianCost R a) (measurable_pairCost R a) (pairCost_diag R a)
    (C := cutoffEntropyFactor R a) ENNReal.ofReal_ne_top
    (fun x => hBound (abs_cutoffDerivative_le hR x))
    (fun z => hBound (abs_cutoffQuotient_le hR z.1 z.2))
  have hEnergy : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (cutoffQuotient R z.1 z.2 ^ 2)) =
      halfSobolevEnergy unitCutoff := by
    simpa only [cutoffQuotient, halfSobolevEnergy_cutoff hR] using
      lintegral_sq_differenceQuotient (continuous_cutoff R).measurable
  rw [lintegral_sq_cutoffDerivative hR, hEnergy] at h
  exact h

theorem lintegral_configurationSymmetricCost_lt_top {P : PointProcess} (hI : UnitIntensity P)
    (hPair : BoundedTwoPointDensity P) {β R a : ℝ} (ha : |a| < R) :
    (∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration)) < ⊤ := by
  obtain ⟨M, hM, hMBound⟩ := hPair.exists_le_volume
  apply (lintegral_configurationSymmetricCost_le hI hMBound ha).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hM halfSobolevEnergy_unitCutoff_lt_top)⟩)

theorem ae_configurationSymmetricCost_lt_top {β R a : ℝ} {P : PointProcess}
    (h : (∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration)) < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), configurationSymmetricCost β R a γ < ⊤ :=
  ae_lt_top (measurable_configurationSymmetricCost β R a) h.ne

theorem integrable_configurationSymmetricCost_toReal {β R a : ℝ} {P : PointProcess}
    (h : (∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration)) < ⊤) :
    Integrable (fun γ => (configurationSymmetricCost β R a γ).toReal)
      (P : Measure Configuration) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_configurationSymmetricCost β R a).aemeasurable h.ne

end SineBetaTailTriviality

end
