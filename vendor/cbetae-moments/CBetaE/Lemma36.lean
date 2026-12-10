/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BalancedSliceIntegrability
public import CBetaE.CoefficientComparison

/-! # Lemma 3.6: the exact k=2 admissible interval -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

theorem arrayReductionConstant_pos {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    0 < arrayReductionConstant delta m := by
  have hP : 0 < ∏ i : Fin m, Real.Gamma (((i.val : ℝ) + 1) * delta) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (mul_pos (by positivity) hd)
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos hd) _) (pow_pos hP _)

theorem ofReal_mul_lt_top_iff_of_pos {C : ℝ} (hC : 0 < C) (x : ℝ≥0∞) :
    ENNReal.ofReal C * x < ⊤ ↔ x < ⊤ := by
  constructor
  · intro h
    rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
    · exact h.2
    · exact False.elim ((ENNReal.ofReal_pos.mpr hC).ne' h)
    · rw [h]; exact ENNReal.zero_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top

namespace Continuous

theorem leadingCoefficient_two_eq_sliceWeight (n : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 2 (n + 1) beta hb = ENNReal.ofReal (arrayReductionConstant (2 / beta) (2 * (n + 1))) *
      ∫⁻ t, balancedSliceWeight n (2 / beta) t := by
  rw [leadingCoefficient_two_reduced (by omega : 0 < n + 1)]
  congr 1
  have hs : MeasurableSet {t | balancedMiddleRow (by omega : 0 < n + 1) t ∈ orderedUnitRegion (2 * (n + 1))} :=
    (isOpen_orderedUnitRegion _).measurableSet.preimage (measurable_balancedMiddleRow (by omega))
  rw [← lintegral_indicator hs]
  rfl

/-- The explicit Gamma prefactor is positive and finite, so the source
coefficient and its reduced slice have precisely the same finiteness. -/
theorem leadingCoefficient_two_finite_iff_slice (n : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 2 (n + 1) beta hb < ⊤ ↔ (∫⁻ t, balancedSliceWeight n (2 / beta) t) < ⊤ := by
  rw [leadingCoefficient_two_eq_sliceWeight]
  exact ofReal_mul_lt_top_iff_of_pos (arrayReductionConstant_pos (div_pos (by norm_num) hb) _) _

/-- All positive beta, including the critical equality: finiteness holds
exactly below 4q^2. This theorem requires no Matsumoto hypothesis. -/
theorem leadingCoefficient_two_lt_top_iff {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 2 q beta hb < ⊤ ↔ beta < 4 * (q : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hqR : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  by_cases hb2 : beta ≤ 2
  · have ha := mem_admissible_of_le_two 2 (n + 1) hb hb2
    have hbound : beta < 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact iff_of_true ha.choose_spec hbound
  · have hd : 0 < 2 / beta := div_pos (by norm_num) hb
    have hd' : 2 / beta ≤ 1 := (div_le_one hb).mpr (le_of_lt (lt_of_not_ge hb2))
    rw [leadingCoefficient_two_finite_iff_slice, balancedSlice_finite_iff n hd hd']
    have he : 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (2 / beta) = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 / beta := by ring
    rw [he, lt_div_iff₀ hb, one_mul]

/-- Lemma 3.6, with exactly the source admissible-set definition. -/
theorem lemma_3_6 {q : ℕ} (hq : 0 < q) : admissible 2 q = Ioo 0 (4 * (q : ℝ) ^ 2) := by
  ext beta
  constructor
  · rintro ⟨hb, hfin⟩
    exact ⟨hb, (leadingCoefficient_two_lt_top_iff hq beta hb).mp hfin⟩
  · rintro ⟨hb, hbound⟩
    exact ⟨hb, (leadingCoefficient_two_lt_top_iff hq beta hb).mpr hbound⟩

/-- The coefficient is infinite at and above the critical beta. -/
theorem leadingCoefficient_two_eq_top {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hcrit : 4 * (q : ℝ) ^ 2 ≤ beta) : leadingCoefficient 2 q beta hb = ⊤ := by
  apply not_lt_top_iff.mp
  rw [leadingCoefficient_two_lt_top_iff hq beta hb]
  exact not_lt.mpr hcrit

end Continuous
end CBetaE

end
